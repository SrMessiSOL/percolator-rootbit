//! Check candidate-created and traded accounts against upstream host predicates.
use percolator_prog::state::{market_slot_capacity, market_view_mut, portfolio_view_mut_for_market_slots};
use std::io::{self, Read};

fn bytes(stream: &mut impl Read, len: u32) -> Vec<u8> {
    assert!(len > 0 && len <= 10 * 1024 * 1024);
    let mut data = vec![0; len as usize];
    stream.read_exact(&mut data).unwrap();
    data
}

fn main() {
    let mut source = io::stdin().lock();
    let mut header = [0; 9];
    let mut opened = 0;
    let mut traded = 0;
    while source.read(&mut header[..1]).unwrap() == 1 {
        source.read_exact(&mut header[1..]).unwrap();
        let mut m = bytes(&mut source, u32::from_le_bytes(header[1..5].try_into().unwrap()));
        let mut p = bytes(&mut source, u32::from_le_bytes(header[5..9].try_into().unwrap()));
        let before = (m.clone(), p.clone());
        let slots = market_slot_capacity(&m).unwrap();
        let (_, mut group) = market_view_mut(&mut m).unwrap();
        let mut portfolio = portfolio_view_mut_for_market_slots(&mut p, slots).unwrap();
        portfolio.validate_with_market(&group.as_view()).unwrap();
        group.validate_shape().unwrap();
        if header[0] == 6 {
            // A trade must leave the full certificate current, even after the last leg closes.
            let stored = portfolio.header.health_cert.try_to_runtime().unwrap();
            let refreshed = group.full_account_refresh_not_atomic(&mut portfolio).unwrap();
            assert_eq!(refreshed, stored);
        }
        assert_eq!(before, (m, p));
        match header[0] {
            1 => opened += 1,
            6 => traded += 1,
            _ => panic!("unexpected phase"),
        }
    }
    assert!(opened > 0 && traded > 0);
    println!("validated open={opened} trade={traded}");
}
