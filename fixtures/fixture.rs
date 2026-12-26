use percolator::{MarketGroupV16HeaderAccount as M, PortfolioAccountV16Account as P, V16Config};
use percolator_prog::{constants::*, state::*};
use std::mem::offset_of;
fn main() {
    println!(
        "domain {} {}",
        16 + offset_of!(P, source_domains),
        std::mem::size_of::<percolator::PortfolioSourceDomainV16Account>()
    );
    println!(
        "stale {} good {}",
        16 + offset_of!(WrapperConfigV16, permissionless_resolve_stale_slots),
        16 + offset_of!(WrapperConfigV16, last_good_oracle_slot)
    );
    println!("current {}", 464 + offset_of!(M, current_slot));
    use percolator::EngineAssetSlotV16Account as E;
    println!(
        "credit {} {}",
        offset_of!(E, source_credit_long),
        offset_of!(E, source_credit_short)
    );
    assert_eq!(
        [
            MARKET_GROUP_OFF + offset_of!(M, vault),
            MARKET_GROUP_OFF + offset_of!(M, c_tot),
            MARKET_GROUP_OFF + offset_of!(M, mode),
            16 + offset_of!(P, capital),
            16 + offset_of!(P, source_domains),
            16 + offset_of!(P, close_progress),
            PORTFOLIO_ACCOUNT_LEN
        ],
        [749, 781, 1058, 148, 2660, 9057, 9419]
    );
    let path = std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    let mut w = WrapperConfigV16::default();
    w.marketauth = [1; 32];
    w.collateral_mint = [24; 32];
    w.oracle_mode = ORACLE_MODE_MANUAL;
    w.mark_ewma_e6 = 1000000;
    w.mark_ewma_halflife_slots = DEFAULT_MARK_EWMA_HALFLIFE_SLOTS;
    w.oracle_target_price_e6 = 1000000;
    let mut c = V16Config::public_user_fund(1, 0, 10);
    c.min_nonzero_mm_req = 1;
    c.min_nonzero_im_req = 2;
    c.maintenance_margin_bps = 10000;
    c.initial_margin_bps = 10000;
    c.max_trading_fee_bps = 10000;
    c.max_price_move_bps_per_slot = 10000;
    c.max_accrual_dt_slots = 1;
    c.min_funding_lifetime_slots = 1;
    for n in [1, 2, 5] {
        let mut m = vec![0; market_account_len_for_capacity(n).unwrap()];
        let mut p = vec![0; PORTFOLIO_ACCOUNT_LEN];
        init_market_account_zero_copy(&mut m, &w, c, [21; 32], 1000000, 0).unwrap();
        init_portfolio_account_zero_copy(
            &mut p,
            [21; 32],
            [22; 32],
            [
                250, 72, 52, 20, 127, 110, 105, 12, 54, 147, 239, 246, 19, 54, 4, 100, 3, 205, 138,
                226, 161, 79, 49, 179, 196, 7, 53, 133, 105, 35, 149, 101,
            ],
            0,
            n,
            1,
        )
        .unwrap();
        for off in [2660, 2664, 2672, 8931] {
            let mut mm = m.clone();
            let mut pp = p.clone();
            pp[off] = 1;
            let (_, mut group) = market_view_mut(&mut mm).unwrap();
            let mut view = portfolio_view_mut_for_market_slots(&mut pp, n).unwrap();
            println!(
                "host {n} {off} {:?}",
                group.deposit_not_atomic(&mut view, 7)
            );
        }
        std::fs::write(path.join(format!("market{n}.bin")), m).unwrap();
        std::fs::write(path.join(format!("portfolio{n}.bin")), p).unwrap();
    }
    use percolator::{AssetStateV16Account as A, V16ConfigAccount as C};
    println!(
        "epochs modes cap {:?}",
        [
            offset_of!(A, epoch_long),
            offset_of!(A, epoch_short),
            offset_of!(A, mode_long),
            offset_of!(A, mode_short),
            496 + offset_of!(C, max_portfolio_assets)
        ]
    );
    println!(
        "legs {} stride {} valid {}",
        16 + offset_of!(P, legs),
        std::mem::size_of::<percolator::PortfolioLegV16Account>(),
        16 + offset_of!(P, health_cert) + offset_of!(percolator::HealthCertV16Account, valid)
    );
    println!(
        "neg loss {} {}",
        464 + offset_of!(M, negative_pnl_account_count),
        16 + offset_of!(P, residual_crystallized_loss_atoms_total)
    );
    println!(
        "vault total mode capital credits bitmap cert close {:?}",
        [
            MARKET_GROUP_OFF + offset_of!(M, vault),
            MARKET_GROUP_OFF + offset_of!(M, c_tot),
            MARKET_GROUP_OFF + offset_of!(M, mode),
            16 + offset_of!(P, capital),
            16 + offset_of!(P, fee_credits),
            16 + offset_of!(P, active_bitmap),
            16 + offset_of!(P, health_cert),
            16 + offset_of!(P, close_progress)
        ]
    );
}
