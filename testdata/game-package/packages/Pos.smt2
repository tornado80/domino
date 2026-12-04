; holds in G, where `Get` returns 1; fails for the template, where `Get` is an open call
(define-package-invariant nonneg
  (>= pkg.w 0))
; holds in G too (Get returns 1); fails for the template
(define-package-invariant small
  (<= pkg.w 1))
