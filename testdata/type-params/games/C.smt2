(define-game-invariant ones
  (forall ((x Domain))
    (or (is-mk-none (select game.P.seen x))
        (= (maybe-get (select game.P.seen x)) 1))))
