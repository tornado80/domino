(define-game-invariant empty
  (forall ((x Domain))
    (is-mk-none (select game.P.seen x))))
