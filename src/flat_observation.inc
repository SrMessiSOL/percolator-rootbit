require is_zero(item.flags) == 1 else 34
if item.mode == 3
    require item.mark == item.target else 34
else
    require item.mode == 0 else 34
    require item.effective == item.target else 34
end
require item.target > 0 else 34
require item.target <= 1000000000000 else 34
