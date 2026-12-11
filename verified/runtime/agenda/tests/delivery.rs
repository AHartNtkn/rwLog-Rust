use rwlog_agenda::delivery::{
    commit_publication, consume_reader, register, wake_reader, DeliveryError, Reader,
};
use rwlog_agenda::queue::{dispatch, schedule, Dispatched};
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
    assert!(matches!(
        dispatch(&mut pending, 12, 14),
        Dispatched::Ready {
            next: 13,
            work: "first",
        }
    ));
    assert!(matches!(
        dispatch(&mut pending, 13, 14),
        Dispatched::Ready {
            next: 14,
            work: "second",
        }
    ));
    assert!(matches!(dispatch(&mut pending, 14, 14), Dispatched::Idle));
}
