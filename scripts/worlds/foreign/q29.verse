// A number in binary.
nat(n: int)<decides> := { n >= 0; n };

pos(n: int)<decides> := { n > 0; n };

// The bits of n from the one worth `bit` upwards, and what is left of n.
bits(n: nat, bit: pos): type{(:string, :nat)} :=
  if (bit > n) then { ("", n) } else {
    (high: string, left: nat) = bits[n, bit * 2];
    if (left >= bit) then { (high + "1", left - bit) } else { (high + "0", left) }
  };

binary(n: nat): string := if (n = 0) then { "0" } else { bits(n, 1)[0] };

for (n: (0, 1, 6, 255)) { binary(n) }
