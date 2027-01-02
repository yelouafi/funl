// Caesar cipher: shift lower-case letters, leave the rest.
letters := "abcdefghijklmnopqrstuvwxyz";

wrap(n: int): int :=
  if (n < 0) then { wrap[n + 26] } else {
    if (n >= 26) then { wrap[n - 26] } else { n }
  };

encode(text: string, shift: int): string := {
  by := wrap(shift);
  for (c: text) {
    if (letters[i: int] = c) then { letters[wrap(i + by)] } else { c }
  }
};

secret := encode("attack at dawn!", 3);
(secret, encode(secret, -3))
