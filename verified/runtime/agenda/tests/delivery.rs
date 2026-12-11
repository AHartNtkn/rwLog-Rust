use rwlog_agenda::delivery::{
    commit_publication, consume_reader, register, wake_reader, DeliveryError, DeliveryWork,
    Publication, Reader,
};
use rwlog_agenda::publication::publish_leaf;
use rwlog_agenda::queue::{offer, schedule, Offer};
use rwlog_agenda::Outstanding;
use std::collections::VecDeque;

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
    struct Work;

    impl DeliveryWork for Work {
        fn consume(_: usize, _: usize) -> Self {
            Work
        }

        fn wake(_: usize, _: usize, _: usize) -> Self {
            Work
        }
    }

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
