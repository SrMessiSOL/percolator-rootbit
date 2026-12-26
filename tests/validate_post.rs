//! Recheck exact post-state bytes with the upstream host library, outside the VM.
//! Input is a sequence of (tag, market_size, portfolio_size, market, portfolio).
use percolator_prog::state::{market_slot_capacity, market_view_mut, portfolio_view_mut_for_market_slots};
use std::io::{self, Read};

fn record(r: &mut impl Read, len: u32) -> Vec<u8> {
    assert!(len > 0 && len <= 10 * 1024 * 1024);
    let mut bytes = vec![0; len as usize];
    r.read_exact(&mut bytes).unwrap();
    bytes
}

fn main() {
    let prefixes = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => false,
        [mode] if mode == "--prefixes" => true,
        _ => panic!("usage: validate_post [--prefixes]"),
    };
    let mut stream = io::stdin().lock();
    let mut header = [0; 9];
    let mut counts = [0usize; 256];
    while stream.read(&mut header[..1]).unwrap() == 1 {
        stream.read_exact(&mut header[1..]).unwrap();
        let tag = header[0];
        assert!(matches!(tag, 3 | 4)
            || (prefixes && matches!(tag, 9 | 37 | 38 | 49 | 54 | 58 | 59)));
        let mut m = record(&mut stream, u32::from_le_bytes(header[1..5].try_into().unwrap()));
        let mut p = record(&mut stream, u32::from_le_bytes(header[5..9].try_into().unwrap()));
        let before = (m.clone(), p.clone());
        let slots = market_slot_capacity(&m).unwrap();
        let (_, group) = market_view_mut(&mut m).unwrap();
        let portfolio = portfolio_view_mut_for_market_slots(&mut p, slots).unwrap();
        portfolio.validate_with_market(&group.as_view()).unwrap();
        group.validate_shape().unwrap();
        assert_eq!(before, (m, p), "input changed during upstream validation");
        counts[tag as usize] += 1;
    }
    assert!(counts[3] > 0 && counts[4] > 0);
    if prefixes {
        println!("upstream validated prefixes={}", counts.iter().sum::<usize>());
    } else {
        println!("upstream validated deposit={} withdraw={}", counts[3], counts[4]);
    }
}
