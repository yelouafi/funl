// Read a "name=value" setting; fails without a "=", or with an empty name.
setting := type{(:string, :string)};

before(s: string, end: int): string := for (s[i: int] = (c: char); i < end) { c };
after(s: string, start: int): string := for (s[i: int] = (c: char); i > start) { c };

readSetting(text: string)<decides>: setting := {
  equals := one { text[i: int] = '='; i };
  equals > 0;
  (before(text, equals), after(text, equals))
};

for (s: ("port=8080", "=x", "debug", "query=a=b", "empty="); r := readSetting[s]) { r }
