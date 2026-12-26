# Accept the original trade certificates or the pair refreshed by an
# earlier reduction. Both must account for every still-open instrument.
for block in 0..24
    let origin:u64 = 2660 + block * 256
    require is_zero(a, origin, 256) == 1 else 34
    require is_zero(b, origin, 256) == 1 else 34
done
require is_zero(a, 8804, 128) == 1 else 34
require is_zero(b, 8804, 128) == 1 else 34
require is_zero(a, 9012, 16) == 1 else 34
require is_zero(b, 9012, 16) == 1 else 34
let epoch:u64 = load64(a, 9028)
require epoch <= 1 else 34
require load64(a, 9036) == epoch else 34
require load64(b, 9028) == epoch else 34
require load64(b, 9036) == epoch else 34
require is_zero(a, 9053, 256) == 1 else 34
require is_zero(b, 9053, 256) == 1 else 34
require is_zero(a, 9309, 102) == 1 else 34
require is_zero(b, 9309, 102) == 1 else 34
require a.initial == prior_initial else 34
require b.initial == prior_initial else 34
require a.maintenance == prior_maintenance else 34
require b.maintenance == prior_maintenance else 34
require a.worst == prior_notional else 34
require b.worst == prior_notional else 34
require a.deficit == 0 else 34
require b.deficit == 0 else 34
require a.certified_bitmap == prior_bitmap else 34
require b.certified_bitmap == prior_bitmap else 34
