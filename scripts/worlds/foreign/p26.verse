// Call the score of a tennis game from the points of both players.
nat(n: int)<decides> := { n >= 0; n };
calls := ("love", "fifteen", "thirty", "forty");

tennisScore(server: nat, receiver: nat): string := {
  lead := server - receiver;
  if (server < 4; receiver < 4; server + receiver < 6) then {
    calls[server] + "-" + if (lead = 0) then { "all" } else { calls[receiver] }
  } else {
    if (lead = 0) then { "deuce" } else {
      who := if (lead > 0) then { "server" } else { "receiver" };
      if (-1 <= lead <= 1) then { "advantage " + who } else { "game " + who }
    }
  }
};

(tennisScore(1, 1), tennisScore(2, 3), tennisScore(3, 3), tennisScore(5, 4), tennisScore(4, 1), tennisScore(5, 7))
