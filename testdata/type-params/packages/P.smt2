(define-package-invariant ones
  (forall ((x T))
    (or (is-mk-none (select pkg.seen x))
        (= (maybe-get (select pkg.seen x)) 1))))
