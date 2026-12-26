if amount != 0
    invoke(spl,[write(user),write(custody),sign(owner)],[u8(3),u64(qty)])
end
accept
