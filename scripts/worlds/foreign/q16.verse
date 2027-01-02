// Shift the small letters of a text by k places; leave the rest alone.
alphabet := "abcdefghijklmnopqrstuvwxyz";
shift(k: int)<decides> := { 0 <= k < 26; k };

encode(text: string, k: shift): string :=
  for (c: text) {
    if (i: int; alphabet[i] = c)
      then { one { alphabet[i + k] | alphabet[i + k - 26] } }
      else { c }
  };

secret := encode("hello, xyz", 3);
(secret, encode(secret, 23))
