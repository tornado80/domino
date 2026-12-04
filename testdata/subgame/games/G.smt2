; a -> b -> c, and r -> c. The subgame of (b) and of (b c) is b and c; its entry points are
; the calls a -> b.Step and r -> c.Set.
(define-game-invariant calls
  (>= game.a.calls 0))
; the calls into b keep b.w in {0, 1}
(define-game-invariant wone packages (b)
  (or (= game.b.w 0) (= game.b.w 1)))
; the entry point r -> c.Set with x > 1 breaks this one
(define-game-invariant small packages (b c)
  (<= game.c.v 1))
