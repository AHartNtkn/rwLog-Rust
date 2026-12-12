use rwlog_agenda::delivery::{
    commit_publication, consume_reader, register, register_active, service_wake, wake_reader,
    DeliveryError, DeliveryWork, Publication, Reader,
};
use rwlog_agenda::publication::publish_leaf;
use rwlog_agenda::queue::{offer, schedule, Offer};
use rwlog_agenda::Outstanding;
use std::collections::VecDeque;

struct Work;

impl DeliveryWork for Work {
    fn consume(_: usize, _: usize) -> Self {
        Work
    }

    fn wake(_: usize, _: usize, _: usize) -> Self {
        Work
    }

    fn close_readers(_: usize, _: usize, _: usize) -> Self {
        Work
    }
}

#[test]
fn refused_changes_keep_committed_rows_and_routes() {
    let mut readers = vec![Reader {
        route: 5,
        next: 0,
        queued: true,
    }];
    let before = readers.clone();
    assert_eq!(
        register(&mut readers, 1, 9, usize::MAX),
        Err(DeliveryError::Capacity),
    );
    assert_eq!(
        wake_reader(&mut readers, 1, 0, 2),
        Err(DeliveryError::Invalid)
    );
    assert_eq!(
        consume_reader(&mut readers, 1, 0, 0),
        Err(DeliveryError::Invalid)
    );
    assert_eq!(readers, before);

    let mut rows = vec!["retained"];
    let mut leaf = None;
    let debt = Outstanding {
        deliveries: usize::MAX,
        publications: 1,
        ..Outstanding::default()
    };
    assert_eq!(
        commit_publication(&mut rows, &mut leaf, 1, "new", debt),
        Err(DeliveryError::Capacity),
    );
    assert_eq!(rows, ["retained"]);
    assert_eq!(leaf, None);
}

#[test]
fn issued_tickets_and_payloads_stay_in_fifo_order() {
    let mut pending = VecDeque::new();
    assert_eq!(schedule(&mut pending, 12, "first"), Some(13));
    assert_eq!(schedule(&mut pending, 13, "second"), Some(14));
    assert_eq!(schedule(&mut pending, u64::MAX, "refused"), None);
    let mut first = 12;
    assert!(matches!(
        offer(&mut pending, &mut first, 14),
        Offer::Ready("first")
    ));
    assert_eq!(first, 13);
    assert!(matches!(
        offer(&mut pending, &mut first, 14),
        Offer::Ready("second")
    ));
    assert_eq!(first, 14);
    assert!(matches!(offer(&mut pending, &mut first, 14), Offer::Idle));
    assert_eq!(first, 14);
}

#[test]
fn refusing_a_wake_ticket_leaves_the_candidate_unpublished() {
    let mut leaves = vec![Some(0), None];
    let mut rows = vec!["retained"];
    let mut pending = VecDeque::new();
    let mut ticket = u64::MAX;
    let before = Outstanding {
        publications: 1,
        ..Outstanding::default()
    };
    let mut debt = before;
    assert_eq!(
        publish_leaf::<_, Work, _>(
            false,
            &mut leaves,
            1,
            &mut rows,
            1,
            "new",
            &mut debt,
            0,
            &mut pending,
            &mut ticket,
        ),
        Err(DeliveryError::Capacity)
    );
    assert_eq!(leaves, [Some(0), None]);
    assert_eq!(rows, ["retained"]);
    assert_eq!(debt, before);
    assert!(pending.is_empty());
    assert_eq!(ticket, u64::MAX);

    assert_eq!(
        publish_leaf(
            false,
            &mut leaves,
            0,
            &mut rows,
            1,
            "retained",
            &mut debt,
            0,
            &mut pending,
            &mut ticket,
        ),
        Ok(Publication::Duplicate)
    );
    assert_eq!(rows, ["retained"]);
    assert_eq!(debt.publications, 0);
    assert!(pending.is_empty());
    assert_eq!(ticket, u64::MAX);
}

#[test]
fn closed_publication_preserves_the_retained_prefix_and_agenda() {
    let mut leaves = vec![Some(0), None];
    let mut rows = vec!["retained"];
    let mut pending = VecDeque::new();
    let mut ticket = schedule(&mut pending, 10, Work).unwrap();
    let before = Outstanding {
        publications: 1,
        ..Outstanding::default()
    };
    let mut debt = before;

    for path in [0, 1] {
        assert_eq!(
            publish_leaf(
                true,
                &mut leaves,
                path,
                &mut rows,
                1,
                "candidate",
                &mut debt,
                0,
                &mut pending,
                &mut ticket,
            ),
            Err(DeliveryError::Invalid)
        );
    }

    assert_eq!(leaves, [Some(0), None]);
    assert_eq!(rows, ["retained"]);
    assert_eq!(debt, before);
    assert_eq!(ticket, 11);
    assert_eq!(pending.len(), 1);
    assert_eq!(pending.front().unwrap().ticket, 10);
}

#[test]
fn refusing_catch_up_preserves_the_reader_prefix_and_ticket() {
    let mut readers = vec![
        Reader {
            route: 9,
            next: 0,
            queued: false
        };
        2
    ];
    let before = readers.clone();
    let mut pending = VecDeque::new();
    let mut debt = 2;
    let mut ticket = u64::MAX;
    assert_eq!(
        register_active::<_, Work, _>(&mut readers, 1, 0, 3, &mut debt, &mut pending, &mut ticket),
        Err(DeliveryError::Capacity)
    );
    assert_eq!(readers, before);
    assert_eq!(debt, 2);
    assert_eq!(ticket, u64::MAX);
    assert!(pending.is_empty());

    ticket -= 1;
    assert_eq!(
        service_wake(&mut readers, 1, 0, 0, 2, &mut pending, &mut ticket),
        Err(DeliveryError::Capacity)
    );
    assert_eq!(readers, before);
    assert_eq!(ticket, u64::MAX - 1);
    assert!(pending.is_empty());

    let issued = service_wake(&mut readers, 1, 0, 1, 2, &mut pending, &mut ticket).unwrap();
    assert!(issued.armed);
    assert_eq!(issued.successor, None);
    assert!(readers[1].queued);
    assert_eq!(pending.len(), 1);
    assert_eq!(ticket, u64::MAX);
}
