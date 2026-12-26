view cfg = market.config[0] as Engine
    require cfg.max_assets > 0 else 33
    require cfg.max_assets <= 16 else 33
    require u32(cfg.max_assets) <= cfg.slots else 33
