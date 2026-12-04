; the entry points of the subgame (q1 q2) are q1.Ping and q2.Ping: one oracle name
(define-game-invariant both packages (q1 q2)
  (>= game.q1.n 0))
