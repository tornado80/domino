(declare-datatype Ctr-Step-calls
                  ((mk-Ctr-Step-calls (Ctr-Step-calls-1 (Maybe Bits_n)))))

(declare-datatype Ctr-Get-calls
                  ((mk-Ctr-Get-calls (Ctr-Get-calls-1 (Maybe Bits_n)))))

(declare-datatype <PackageConsts_Ctr_<$<!n!>$>>
                  ((<mk-pkg-consts-Ctr-<$<!n!>$>> (<pkg-consts-Ctr-<$<!n!>$>-n> Int))))

(declare-datatype <PackageState_Ctr_<$<!n!>$>>
                  ((<mk-pkg-state-Ctr-<$<!n!>$>> (<pkg-state-Ctr-<$<!n!>$>-ctr> Int)
                                                 (<pkg-state-Ctr-<$<!n!>$>-seen> (Array Int
                                                                                        (Maybe Bits_n))))))

(declare-datatype <TheoremConsts_Ctr$Invariant>
                  ((<mk-theorem-consts-Ctr$Invariant> (<theorem-consts-Ctr$Invariant-n> Int))))

(declare-datatype <GameConsts_Ctr$Invariant_<$<!n!>$>>
                  ((<mk-game-consts-Ctr$Invariant-<$<!n!>$>> (<game-consts-Ctr$Invariant-<$<!n!>$>-n> Int))))

(declare-datatype <GameState_Ctr$Invariant_<$<!n!>$>>
                  ((<mk-game-Ctr$Invariant-<$<!n!>$>> (<game-Ctr$Invariant-<$<!n!>$>-pkgstate-Ctr> <PackageState_Ctr_<$<!n!>$>>))))

(define-fun <gameconsts-Ctr$Invariant-Ctr$Invariant>
            ((<theorem-consts> <TheoremConsts_Ctr$Invariant>))
            <GameConsts_Ctr$Invariant_<$<!n!>$>>
            (let ((n (<theorem-consts-Ctr$Invariant-n> <theorem-consts>)))
                 (<mk-game-consts-Ctr$Invariant-<$<!n!>$>> n)))

(define-fun <pkgconsts-Ctr$Invariant-<$<!n!>$>-Ctr>
            ((<game-consts> <GameConsts_Ctr$Invariant_<$<!n!>$>>))
            <PackageConsts_Ctr_<$<!n!>$>>
            (let ((n (<game-consts-Ctr$Invariant-<$<!n!>$>-n> <game-consts>)))
                 (<mk-pkg-consts-Ctr-<$<!n!>$>> n)))

(declare-datatype <OracleReturn_Ctr$Invariant_<$<!n!>$>_Ctr_<$<!n!>$>_Step>
                  ((<mk-oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Step> (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Step-game-state> <GameState_Ctr$Invariant_<$<!n!>$>>)
                                                                                  (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Step-return-value-or-abort> (ReturnValue Bits_n)))))

(declare-datatype <OracleReturn_Ctr$Invariant_<$<!n!>$>_Ctr_<$<!n!>$>_Peek>
                  ((<mk-oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Peek> (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Peek-game-state> <GameState_Ctr$Invariant_<$<!n!>$>>)
                                                                                  (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Peek-return-value-or-abort> (ReturnValue Int)))))

(declare-datatype <OracleReturn_Ctr$Invariant_<$<!n!>$>_Ctr_<$<!n!>$>_Get>
                  ((<mk-oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Get> (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Get-game-state> <GameState_Ctr$Invariant_<$<!n!>$>>)
                                                                                 (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Get-return-value-or-abort> (ReturnValue Bits_n)))))

(define-fun <oracle-Ctr$Invariant-Ctr$Invariant-Ctr-Ctr-<$<!n!>$>-Step>
            ((<game-state> <GameState_Ctr$Invariant_<$<!n!>$>>)
             (<game-consts> <GameConsts_Ctr$Invariant_<$<!n!>$>>)
             (x Int)
             (calls$ Ctr-Step-calls))
            <OracleReturn_Ctr$Invariant_<$<!n!>$>_Ctr_<$<!n!>$>_Step>
            (let ((ctr (<pkg-state-Ctr-<$<!n!>$>-ctr> (<game-Ctr$Invariant-<$<!n!>$>-pkgstate-Ctr> <game-state>)))
                  (seen (<pkg-state-Ctr-<$<!n!>$>-seen> (<game-Ctr$Invariant-<$<!n!>$>-pkgstate-Ctr> <game-state>))))
                 (let ((n (<pkg-consts-Ctr-<$<!n!>$>-n> (<pkgconsts-Ctr$Invariant-<$<!n!>$>-Ctr> <game-consts>))))
                      (let ((open$1 (Ctr-Step-calls-1 calls$)))
                           (ite (>= x
                                    0)
                                (ite (= open$1
                                        (as mk-none
                                            (Maybe Bits_n)))
                                     (<mk-oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Step> <game-state>
                                                                                                    (as mk-abort
                                                                                                        (ReturnValue Bits_n)))
                                     (let ((<unwrap-1> (maybe-get open$1)))
                                          (let ((y <unwrap-1>))
                                               (let ((seen (store seen
                                                                  ctr
                                                                  (mk-some y))))
                                                    (let ((ctr (+ ctr
                                                                  1)))
                                                         (<mk-oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Step> (<mk-game-Ctr$Invariant-<$<!n!>$>> (<mk-pkg-state-Ctr-<$<!n!>$>> ctr
                                                                                                                                                                                         seen))
                                                                                                                        (mk-return-value y)))))))
                                (let ((<game-state> (<mk-game-Ctr$Invariant-<$<!n!>$>> (<mk-pkg-state-Ctr-<$<!n!>$>> ctr
                                                                                                                     seen))))
                                     (<mk-oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Step> <game-state>
                                                                                                    (as mk-abort
                                                                                                        (ReturnValue Bits_n)))))))))

(define-fun <oracle-Ctr$Invariant-Ctr$Invariant-Ctr-Ctr-<$<!n!>$>-Peek>
            ((<game-state> <GameState_Ctr$Invariant_<$<!n!>$>>)
             (<game-consts> <GameConsts_Ctr$Invariant_<$<!n!>$>>))
            <OracleReturn_Ctr$Invariant_<$<!n!>$>_Ctr_<$<!n!>$>_Peek>
            (let ((ctr (<pkg-state-Ctr-<$<!n!>$>-ctr> (<game-Ctr$Invariant-<$<!n!>$>-pkgstate-Ctr> <game-state>)))
                  (seen (<pkg-state-Ctr-<$<!n!>$>-seen> (<game-Ctr$Invariant-<$<!n!>$>-pkgstate-Ctr> <game-state>))))
                 (let ((n (<pkg-consts-Ctr-<$<!n!>$>-n> (<pkgconsts-Ctr$Invariant-<$<!n!>$>-Ctr> <game-consts>))))
                      (<mk-oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Peek> (<mk-game-Ctr$Invariant-<$<!n!>$>> (<mk-pkg-state-Ctr-<$<!n!>$>> ctr
                                                                                                                                                      seen))
                                                                                     (mk-return-value ctr)))))

(define-fun <oracle-Ctr$Invariant-Ctr$Invariant-Ctr-Ctr-<$<!n!>$>-Get>
            ((<game-state> <GameState_Ctr$Invariant_<$<!n!>$>>)
             (<game-consts> <GameConsts_Ctr$Invariant_<$<!n!>$>>)
             (x Int)
             (calls$ Ctr-Get-calls))
            <OracleReturn_Ctr$Invariant_<$<!n!>$>_Ctr_<$<!n!>$>_Get>
            (let ((ctr (<pkg-state-Ctr-<$<!n!>$>-ctr> (<game-Ctr$Invariant-<$<!n!>$>-pkgstate-Ctr> <game-state>)))
                  (seen (<pkg-state-Ctr-<$<!n!>$>-seen> (<game-Ctr$Invariant-<$<!n!>$>-pkgstate-Ctr> <game-state>))))
                 (let ((n (<pkg-consts-Ctr-<$<!n!>$>-n> (<pkgconsts-Ctr$Invariant-<$<!n!>$>-Ctr> <game-consts>))))
                      (let ((open$1 (Ctr-Get-calls-1 calls$)))
                           (ite (= open$1
                                   (as mk-none
                                       (Maybe Bits_n)))
                                (<mk-oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Get> <game-state>
                                                                                              (as mk-abort
                                                                                                  (ReturnValue Bits_n)))
                                (let ((<unwrap-1> (maybe-get open$1)))
                                     (let ((y <unwrap-1>))
                                          (<mk-oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Get> (<mk-game-Ctr$Invariant-<$<!n!>$>> (<mk-pkg-state-Ctr-<$<!n!>$>> ctr
                                                                                                                                                                         seen))
                                                                                                        (mk-return-value y)))))))))

(declare-const <<game-state-Ctr$Invariant-old>>
               <GameState_Ctr$Invariant_<$<!n!>$>>)

(declare-const <<theorem-consts>>
               <TheoremConsts_Ctr$Invariant>)

(define-fun <<game-consts-Ctr$Invariant>>
            ()
            <GameConsts_Ctr$Invariant_<$<!n!>$>>
            (<gameconsts-Ctr$Invariant-Ctr$Invariant> <<theorem-consts>>))

(declare-const <arg-Ctr$Invariant-Step-x>
               Int)

(declare-const <arg-Ctr$Invariant-Step-calls$>
               Ctr-Step-calls)

(declare-const <arg-Ctr$Invariant-Get-x>
               Int)

(declare-const <arg-Ctr$Invariant-Get-calls$>
               Ctr-Get-calls)

(declare-const <return-Ctr$Invariant-Step>
               <OracleReturn_Ctr$Invariant_<$<!n!>$>_Ctr_<$<!n!>$>_Step>)

(assert (= <return-Ctr$Invariant-Step>
           (<oracle-Ctr$Invariant-Ctr$Invariant-Ctr-Ctr-<$<!n!>$>-Step> <<game-state-Ctr$Invariant-old>>
                                                                        <<game-consts-Ctr$Invariant>>
                                                                        <arg-Ctr$Invariant-Step-x>
                                                                        <arg-Ctr$Invariant-Step-calls$>)))

(declare-const return-value-Ctr$Invariant-Ctr-Step
               (ReturnValue Bits_n))

(assert (= return-value-Ctr$Invariant-Ctr-Step
           (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Step-return-value-or-abort> <return-Ctr$Invariant-Step>)))

(declare-const <return-is-abort-Ctr$Invariant-Ctr-Step>
               Bool)

(assert (= <return-is-abort-Ctr$Invariant-Ctr-Step>
           (match return-value-Ctr$Invariant-Ctr-Step
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Ctr$Invariant-new-Step>>
               <GameState_Ctr$Invariant_<$<!n!>$>>)

(assert (= <<game-state-Ctr$Invariant-new-Step>>
           (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Step-game-state> <return-Ctr$Invariant-Step>)))

(declare-const <return-Ctr$Invariant-Peek>
               <OracleReturn_Ctr$Invariant_<$<!n!>$>_Ctr_<$<!n!>$>_Peek>)

(assert (= <return-Ctr$Invariant-Peek>
           (<oracle-Ctr$Invariant-Ctr$Invariant-Ctr-Ctr-<$<!n!>$>-Peek> <<game-state-Ctr$Invariant-old>>
                                                                        <<game-consts-Ctr$Invariant>>)))

(declare-const return-value-Ctr$Invariant-Ctr-Peek
               (ReturnValue Int))

(assert (= return-value-Ctr$Invariant-Ctr-Peek
           (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Peek-return-value-or-abort> <return-Ctr$Invariant-Peek>)))

(declare-const <return-is-abort-Ctr$Invariant-Ctr-Peek>
               Bool)

(assert (= <return-is-abort-Ctr$Invariant-Ctr-Peek>
           (match return-value-Ctr$Invariant-Ctr-Peek
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Ctr$Invariant-new-Peek>>
               <GameState_Ctr$Invariant_<$<!n!>$>>)

(assert (= <<game-state-Ctr$Invariant-new-Peek>>
           (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Peek-game-state> <return-Ctr$Invariant-Peek>)))

(declare-const <return-Ctr$Invariant-Get>
               <OracleReturn_Ctr$Invariant_<$<!n!>$>_Ctr_<$<!n!>$>_Get>)

(assert (= <return-Ctr$Invariant-Get>
           (<oracle-Ctr$Invariant-Ctr$Invariant-Ctr-Ctr-<$<!n!>$>-Get> <<game-state-Ctr$Invariant-old>>
                                                                       <<game-consts-Ctr$Invariant>>
                                                                       <arg-Ctr$Invariant-Get-x>
                                                                       <arg-Ctr$Invariant-Get-calls$>)))

(declare-const return-value-Ctr$Invariant-Ctr-Get
               (ReturnValue Bits_n))

(assert (= return-value-Ctr$Invariant-Ctr-Get
           (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Get-return-value-or-abort> <return-Ctr$Invariant-Get>)))

(declare-const <return-is-abort-Ctr$Invariant-Ctr-Get>
               Bool)

(assert (= <return-is-abort-Ctr$Invariant-Ctr-Get>
           (match return-value-Ctr$Invariant-Ctr-Get
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Ctr$Invariant-new-Get>>
               <GameState_Ctr$Invariant_<$<!n!>$>>)

(assert (= <<game-state-Ctr$Invariant-new-Get>>
           (<oracle-return-Ctr$Invariant-<$<!n!>$>-Ctr-<$<!n!>$>-Get-game-state> <return-Ctr$Invariant-Get>)))

