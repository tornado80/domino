; story SE 46: false for `C`: `Inc` with `c` true increments the counter. A hop that assumes
; it still verifies; the composition check fails.
(define-game-invariant zero
  (= game.P.ctr 0))
