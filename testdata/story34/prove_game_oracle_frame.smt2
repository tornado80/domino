;;  domino prove --game — oracle frame 

(set-logic ALL)

(declare-sort Bits_dkeyl
              0)

(declare-const <0_dkeyl>
               Bits_dkeyl)

(declare-const <1_dkeyl>
               Bits_dkeyl)

(assert (not (= <1_dkeyl>
                <0_dkeyl>)))

(declare-sort Bits_kctl
              0)

(declare-const <0_kctl>
               Bits_kctl)

(declare-const <1_kctl>
               Bits_kctl)

(assert (not (= <1_kctl>
                <0_kctl>)))

(declare-sort Bits_pkeyl
              0)

(declare-const <0_pkeyl>
               Bits_pkeyl)

(declare-const <1_pkeyl>
               Bits_pkeyl)

(assert (not (= <1_pkeyl>
                <0_pkeyl>)))

(declare-sort Bits_skeyl
              0)

(declare-const <0_skeyl>
               Bits_skeyl)

(declare-const <1_skeyl>
               Bits_skeyl)

(assert (not (= <1_skeyl>
                <0_skeyl>)))

(declare-sort Bits_kencr
              0)

(declare-const <0_kencr>
               Bits_kencr)

(declare-const <1_kencr>
               Bits_kencr)

(assert (not (= <1_kencr>
                <0_kencr>)))

(declare-sort Bits_kgenr
              0)

(declare-const <0_kgenr>
               Bits_kgenr)

(declare-const <1_kgenr>
               Bits_kgenr)

(assert (not (= <1_kgenr>
                <0_kgenr>)))

(declare-datatypes ((Maybe 1))
                   ((par (T)
                         ((mk-some (maybe-get T))
                          (mk-none)))))

(declare-datatypes ((ReturnValue 1))
                   ((par (T)
                         ((mk-return-value (return-value T))
                          (mk-abort)))))

(declare-datatype Tuple0
                  ((mk-tuple0)))

(declare-datatypes ((Tuple1 1))
                   ((par (T1)
                         ((mk-tuple1 (el1-1 T1))))))

(declare-datatypes ((Tuple2 2))
                   ((par (T1 T2)
                         ((mk-tuple2 (el2-1 T1)
                                     (el2-2 T2))))))

(declare-datatypes ((Tuple3 3))
                   ((par (T1 T2
                             T3)
                         ((mk-tuple3 (el3-1 T1)
                                     (el3-2 T2)
                                     (el3-3 T3))))))

(declare-datatypes ((Tuple4 4))
                   ((par (T1 T2
                             T3
                             T4)
                         ((mk-tuple4 (el4-1 T1)
                                     (el4-2 T2)
                                     (el4-3 T3)
                                     (el4-4 T4))))))

(declare-datatypes ((Tuple5 5))
                   ((par (T1 T2
                             T3
                             T4
                             T5)
                         ((mk-tuple5 (el5-1 T1)
                                     (el5-2 T2)
                                     (el5-3 T3)
                                     (el5-4 T4)
                                     (el5-5 T5))))))

(declare-datatypes ((Tuple6 6))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6)
                         ((mk-tuple6 (el6-1 T1)
                                     (el6-2 T2)
                                     (el6-3 T3)
                                     (el6-4 T4)
                                     (el6-5 T5)
                                     (el6-6 T6))))))

(declare-datatypes ((Tuple7 7))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7)
                         ((mk-tuple7 (el7-1 T1)
                                     (el7-2 T2)
                                     (el7-3 T3)
                                     (el7-4 T4)
                                     (el7-5 T5)
                                     (el7-6 T6)
                                     (el7-7 T7))))))

(declare-datatypes ((Tuple8 8))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8)
                         ((mk-tuple8 (el8-1 T1)
                                     (el8-2 T2)
                                     (el8-3 T3)
                                     (el8-4 T4)
                                     (el8-5 T5)
                                     (el8-6 T6)
                                     (el8-7 T7)
                                     (el8-8 T8))))))

(declare-datatypes ((Tuple9 9))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9)
                         ((mk-tuple9 (el9-1 T1)
                                     (el9-2 T2)
                                     (el9-3 T3)
                                     (el9-4 T4)
                                     (el9-5 T5)
                                     (el9-6 T6)
                                     (el9-7 T7)
                                     (el9-8 T8)
                                     (el9-9 T9))))))

(declare-datatypes ((Tuple10 10))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10)
                         ((mk-tuple10 (el10-1 T1)
                                      (el10-2 T2)
                                      (el10-3 T3)
                                      (el10-4 T4)
                                      (el10-5 T5)
                                      (el10-6 T6)
                                      (el10-7 T7)
                                      (el10-8 T8)
                                      (el10-9 T9)
                                      (el10-10 T10))))))

(declare-datatypes ((Tuple11 11))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11)
                         ((mk-tuple11 (el11-1 T1)
                                      (el11-2 T2)
                                      (el11-3 T3)
                                      (el11-4 T4)
                                      (el11-5 T5)
                                      (el11-6 T6)
                                      (el11-7 T7)
                                      (el11-8 T8)
                                      (el11-9 T9)
                                      (el11-10 T10)
                                      (el11-11 T11))))))

(declare-datatypes ((Tuple12 12))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12)
                         ((mk-tuple12 (el12-1 T1)
                                      (el12-2 T2)
                                      (el12-3 T3)
                                      (el12-4 T4)
                                      (el12-5 T5)
                                      (el12-6 T6)
                                      (el12-7 T7)
                                      (el12-8 T8)
                                      (el12-9 T9)
                                      (el12-10 T10)
                                      (el12-11 T11)
                                      (el12-12 T12))))))

(declare-datatypes ((Tuple13 13))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13)
                         ((mk-tuple13 (el13-1 T1)
                                      (el13-2 T2)
                                      (el13-3 T3)
                                      (el13-4 T4)
                                      (el13-5 T5)
                                      (el13-6 T6)
                                      (el13-7 T7)
                                      (el13-8 T8)
                                      (el13-9 T9)
                                      (el13-10 T10)
                                      (el13-11 T11)
                                      (el13-12 T12)
                                      (el13-13 T13))))))

(declare-datatypes ((Tuple14 14))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14)
                         ((mk-tuple14 (el14-1 T1)
                                      (el14-2 T2)
                                      (el14-3 T3)
                                      (el14-4 T4)
                                      (el14-5 T5)
                                      (el14-6 T6)
                                      (el14-7 T7)
                                      (el14-8 T8)
                                      (el14-9 T9)
                                      (el14-10 T10)
                                      (el14-11 T11)
                                      (el14-12 T12)
                                      (el14-13 T13)
                                      (el14-14 T14))))))

(declare-datatypes ((Tuple15 15))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15)
                         ((mk-tuple15 (el15-1 T1)
                                      (el15-2 T2)
                                      (el15-3 T3)
                                      (el15-4 T4)
                                      (el15-5 T5)
                                      (el15-6 T6)
                                      (el15-7 T7)
                                      (el15-8 T8)
                                      (el15-9 T9)
                                      (el15-10 T10)
                                      (el15-11 T11)
                                      (el15-12 T12)
                                      (el15-13 T13)
                                      (el15-14 T14)
                                      (el15-15 T15))))))

(declare-datatypes ((Tuple16 16))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16)
                         ((mk-tuple16 (el16-1 T1)
                                      (el16-2 T2)
                                      (el16-3 T3)
                                      (el16-4 T4)
                                      (el16-5 T5)
                                      (el16-6 T6)
                                      (el16-7 T7)
                                      (el16-8 T8)
                                      (el16-9 T9)
                                      (el16-10 T10)
                                      (el16-11 T11)
                                      (el16-12 T12)
                                      (el16-13 T13)
                                      (el16-14 T14)
                                      (el16-15 T15)
                                      (el16-16 T16))))))

(declare-datatypes ((Tuple17 17))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17)
                         ((mk-tuple17 (el17-1 T1)
                                      (el17-2 T2)
                                      (el17-3 T3)
                                      (el17-4 T4)
                                      (el17-5 T5)
                                      (el17-6 T6)
                                      (el17-7 T7)
                                      (el17-8 T8)
                                      (el17-9 T9)
                                      (el17-10 T10)
                                      (el17-11 T11)
                                      (el17-12 T12)
                                      (el17-13 T13)
                                      (el17-14 T14)
                                      (el17-15 T15)
                                      (el17-16 T16)
                                      (el17-17 T17))))))

(declare-datatypes ((Tuple18 18))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18)
                         ((mk-tuple18 (el18-1 T1)
                                      (el18-2 T2)
                                      (el18-3 T3)
                                      (el18-4 T4)
                                      (el18-5 T5)
                                      (el18-6 T6)
                                      (el18-7 T7)
                                      (el18-8 T8)
                                      (el18-9 T9)
                                      (el18-10 T10)
                                      (el18-11 T11)
                                      (el18-12 T12)
                                      (el18-13 T13)
                                      (el18-14 T14)
                                      (el18-15 T15)
                                      (el18-16 T16)
                                      (el18-17 T17)
                                      (el18-18 T18))))))

(declare-datatypes ((Tuple19 19))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19)
                         ((mk-tuple19 (el19-1 T1)
                                      (el19-2 T2)
                                      (el19-3 T3)
                                      (el19-4 T4)
                                      (el19-5 T5)
                                      (el19-6 T6)
                                      (el19-7 T7)
                                      (el19-8 T8)
                                      (el19-9 T9)
                                      (el19-10 T10)
                                      (el19-11 T11)
                                      (el19-12 T12)
                                      (el19-13 T13)
                                      (el19-14 T14)
                                      (el19-15 T15)
                                      (el19-16 T16)
                                      (el19-17 T17)
                                      (el19-18 T18)
                                      (el19-19 T19))))))

(declare-datatypes ((Tuple20 20))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20)
                         ((mk-tuple20 (el20-1 T1)
                                      (el20-2 T2)
                                      (el20-3 T3)
                                      (el20-4 T4)
                                      (el20-5 T5)
                                      (el20-6 T6)
                                      (el20-7 T7)
                                      (el20-8 T8)
                                      (el20-9 T9)
                                      (el20-10 T10)
                                      (el20-11 T11)
                                      (el20-12 T12)
                                      (el20-13 T13)
                                      (el20-14 T14)
                                      (el20-15 T15)
                                      (el20-16 T16)
                                      (el20-17 T17)
                                      (el20-18 T18)
                                      (el20-19 T19)
                                      (el20-20 T20))))))

(declare-datatypes ((Tuple21 21))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21)
                         ((mk-tuple21 (el21-1 T1)
                                      (el21-2 T2)
                                      (el21-3 T3)
                                      (el21-4 T4)
                                      (el21-5 T5)
                                      (el21-6 T6)
                                      (el21-7 T7)
                                      (el21-8 T8)
                                      (el21-9 T9)
                                      (el21-10 T10)
                                      (el21-11 T11)
                                      (el21-12 T12)
                                      (el21-13 T13)
                                      (el21-14 T14)
                                      (el21-15 T15)
                                      (el21-16 T16)
                                      (el21-17 T17)
                                      (el21-18 T18)
                                      (el21-19 T19)
                                      (el21-20 T20)
                                      (el21-21 T21))))))

(declare-datatypes ((Tuple22 22))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22)
                         ((mk-tuple22 (el22-1 T1)
                                      (el22-2 T2)
                                      (el22-3 T3)
                                      (el22-4 T4)
                                      (el22-5 T5)
                                      (el22-6 T6)
                                      (el22-7 T7)
                                      (el22-8 T8)
                                      (el22-9 T9)
                                      (el22-10 T10)
                                      (el22-11 T11)
                                      (el22-12 T12)
                                      (el22-13 T13)
                                      (el22-14 T14)
                                      (el22-15 T15)
                                      (el22-16 T16)
                                      (el22-17 T17)
                                      (el22-18 T18)
                                      (el22-19 T19)
                                      (el22-20 T20)
                                      (el22-21 T21)
                                      (el22-22 T22))))))

(declare-datatypes ((Tuple23 23))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22
                             T23)
                         ((mk-tuple23 (el23-1 T1)
                                      (el23-2 T2)
                                      (el23-3 T3)
                                      (el23-4 T4)
                                      (el23-5 T5)
                                      (el23-6 T6)
                                      (el23-7 T7)
                                      (el23-8 T8)
                                      (el23-9 T9)
                                      (el23-10 T10)
                                      (el23-11 T11)
                                      (el23-12 T12)
                                      (el23-13 T13)
                                      (el23-14 T14)
                                      (el23-15 T15)
                                      (el23-16 T16)
                                      (el23-17 T17)
                                      (el23-18 T18)
                                      (el23-19 T19)
                                      (el23-20 T20)
                                      (el23-21 T21)
                                      (el23-22 T22)
                                      (el23-23 T23))))))

(declare-datatypes ((Tuple24 24))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22
                             T23
                             T24)
                         ((mk-tuple24 (el24-1 T1)
                                      (el24-2 T2)
                                      (el24-3 T3)
                                      (el24-4 T4)
                                      (el24-5 T5)
                                      (el24-6 T6)
                                      (el24-7 T7)
                                      (el24-8 T8)
                                      (el24-9 T9)
                                      (el24-10 T10)
                                      (el24-11 T11)
                                      (el24-12 T12)
                                      (el24-13 T13)
                                      (el24-14 T14)
                                      (el24-15 T15)
                                      (el24-16 T16)
                                      (el24-17 T17)
                                      (el24-18 T18)
                                      (el24-19 T19)
                                      (el24-20 T20)
                                      (el24-21 T21)
                                      (el24-22 T22)
                                      (el24-23 T23)
                                      (el24-24 T24))))))

(declare-datatypes ((Tuple25 25))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22
                             T23
                             T24
                             T25)
                         ((mk-tuple25 (el25-1 T1)
                                      (el25-2 T2)
                                      (el25-3 T3)
                                      (el25-4 T4)
                                      (el25-5 T5)
                                      (el25-6 T6)
                                      (el25-7 T7)
                                      (el25-8 T8)
                                      (el25-9 T9)
                                      (el25-10 T10)
                                      (el25-11 T11)
                                      (el25-12 T12)
                                      (el25-13 T13)
                                      (el25-14 T14)
                                      (el25-15 T15)
                                      (el25-16 T16)
                                      (el25-17 T17)
                                      (el25-18 T18)
                                      (el25-19 T19)
                                      (el25-20 T20)
                                      (el25-21 T21)
                                      (el25-22 T22)
                                      (el25-23 T23)
                                      (el25-24 T24)
                                      (el25-25 T25))))))

(declare-datatypes ((Tuple26 26))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22
                             T23
                             T24
                             T25
                             T26)
                         ((mk-tuple26 (el26-1 T1)
                                      (el26-2 T2)
                                      (el26-3 T3)
                                      (el26-4 T4)
                                      (el26-5 T5)
                                      (el26-6 T6)
                                      (el26-7 T7)
                                      (el26-8 T8)
                                      (el26-9 T9)
                                      (el26-10 T10)
                                      (el26-11 T11)
                                      (el26-12 T12)
                                      (el26-13 T13)
                                      (el26-14 T14)
                                      (el26-15 T15)
                                      (el26-16 T16)
                                      (el26-17 T17)
                                      (el26-18 T18)
                                      (el26-19 T19)
                                      (el26-20 T20)
                                      (el26-21 T21)
                                      (el26-22 T22)
                                      (el26-23 T23)
                                      (el26-24 T24)
                                      (el26-25 T25)
                                      (el26-26 T26))))))

(declare-datatypes ((Tuple27 27))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22
                             T23
                             T24
                             T25
                             T26
                             T27)
                         ((mk-tuple27 (el27-1 T1)
                                      (el27-2 T2)
                                      (el27-3 T3)
                                      (el27-4 T4)
                                      (el27-5 T5)
                                      (el27-6 T6)
                                      (el27-7 T7)
                                      (el27-8 T8)
                                      (el27-9 T9)
                                      (el27-10 T10)
                                      (el27-11 T11)
                                      (el27-12 T12)
                                      (el27-13 T13)
                                      (el27-14 T14)
                                      (el27-15 T15)
                                      (el27-16 T16)
                                      (el27-17 T17)
                                      (el27-18 T18)
                                      (el27-19 T19)
                                      (el27-20 T20)
                                      (el27-21 T21)
                                      (el27-22 T22)
                                      (el27-23 T23)
                                      (el27-24 T24)
                                      (el27-25 T25)
                                      (el27-26 T26)
                                      (el27-27 T27))))))

(declare-datatypes ((Tuple28 28))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22
                             T23
                             T24
                             T25
                             T26
                             T27
                             T28)
                         ((mk-tuple28 (el28-1 T1)
                                      (el28-2 T2)
                                      (el28-3 T3)
                                      (el28-4 T4)
                                      (el28-5 T5)
                                      (el28-6 T6)
                                      (el28-7 T7)
                                      (el28-8 T8)
                                      (el28-9 T9)
                                      (el28-10 T10)
                                      (el28-11 T11)
                                      (el28-12 T12)
                                      (el28-13 T13)
                                      (el28-14 T14)
                                      (el28-15 T15)
                                      (el28-16 T16)
                                      (el28-17 T17)
                                      (el28-18 T18)
                                      (el28-19 T19)
                                      (el28-20 T20)
                                      (el28-21 T21)
                                      (el28-22 T22)
                                      (el28-23 T23)
                                      (el28-24 T24)
                                      (el28-25 T25)
                                      (el28-26 T26)
                                      (el28-27 T27)
                                      (el28-28 T28))))))

(declare-datatypes ((Tuple29 29))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22
                             T23
                             T24
                             T25
                             T26
                             T27
                             T28
                             T29)
                         ((mk-tuple29 (el29-1 T1)
                                      (el29-2 T2)
                                      (el29-3 T3)
                                      (el29-4 T4)
                                      (el29-5 T5)
                                      (el29-6 T6)
                                      (el29-7 T7)
                                      (el29-8 T8)
                                      (el29-9 T9)
                                      (el29-10 T10)
                                      (el29-11 T11)
                                      (el29-12 T12)
                                      (el29-13 T13)
                                      (el29-14 T14)
                                      (el29-15 T15)
                                      (el29-16 T16)
                                      (el29-17 T17)
                                      (el29-18 T18)
                                      (el29-19 T19)
                                      (el29-20 T20)
                                      (el29-21 T21)
                                      (el29-22 T22)
                                      (el29-23 T23)
                                      (el29-24 T24)
                                      (el29-25 T25)
                                      (el29-26 T26)
                                      (el29-27 T27)
                                      (el29-28 T28)
                                      (el29-29 T29))))))

(declare-datatypes ((Tuple30 30))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22
                             T23
                             T24
                             T25
                             T26
                             T27
                             T28
                             T29
                             T30)
                         ((mk-tuple30 (el30-1 T1)
                                      (el30-2 T2)
                                      (el30-3 T3)
                                      (el30-4 T4)
                                      (el30-5 T5)
                                      (el30-6 T6)
                                      (el30-7 T7)
                                      (el30-8 T8)
                                      (el30-9 T9)
                                      (el30-10 T10)
                                      (el30-11 T11)
                                      (el30-12 T12)
                                      (el30-13 T13)
                                      (el30-14 T14)
                                      (el30-15 T15)
                                      (el30-16 T16)
                                      (el30-17 T17)
                                      (el30-18 T18)
                                      (el30-19 T19)
                                      (el30-20 T20)
                                      (el30-21 T21)
                                      (el30-22 T22)
                                      (el30-23 T23)
                                      (el30-24 T24)
                                      (el30-25 T25)
                                      (el30-26 T26)
                                      (el30-27 T27)
                                      (el30-28 T28)
                                      (el30-29 T29)
                                      (el30-30 T30))))))

(declare-datatypes ((Tuple31 31))
                   ((par (T1 T2
                             T3
                             T4
                             T5
                             T6
                             T7
                             T8
                             T9
                             T10
                             T11
                             T12
                             T13
                             T14
                             T15
                             T16
                             T17
                             T18
                             T19
                             T20
                             T21
                             T22
                             T23
                             T24
                             T25
                             T26
                             T27
                             T28
                             T29
                             T30
                             T31)
                         ((mk-tuple31 (el31-1 T1)
                                      (el31-2 T2)
                                      (el31-3 T3)
                                      (el31-4 T4)
                                      (el31-5 T5)
                                      (el31-6 T6)
                                      (el31-7 T7)
                                      (el31-8 T8)
                                      (el31-9 T9)
                                      (el31-10 T10)
                                      (el31-11 T11)
                                      (el31-12 T12)
                                      (el31-13 T13)
                                      (el31-14 T14)
                                      (el31-15 T15)
                                      (el31-16 T16)
                                      (el31-17 T17)
                                      (el31-18 T18)
                                      (el31-19 T19)
                                      (el31-20 T20)
                                      (el31-21 T21)
                                      (el31-22 T22)
                                      (el31-23 T23)
                                      (el31-24 T24)
                                      (el31-25 T25)
                                      (el31-26 T26)
                                      (el31-27 T27)
                                      (el31-28 T28)
                                      (el31-29 T29)
                                      (el31-30 T30)
                                      (el31-31 T31))))))

(declare-datatype Empty
                  ((mk-empty)))

(declare-datatype SampleId
                  ((sample-id (sample-pkg-name String)
                              (sample-oracle-name String)
                              (sample-name String))))

(declare-fun <<func-kem_decaps>>
             (Bits_skeyl Bits_kctl)
             Bits_dkeyl)

(declare-fun <<func-kem_encaps>>
             (Bits_kencr Bits_pkeyl)
             (Tuple2 Bits_dkeyl
                     Bits_kctl))

(declare-fun <<func-kem_gen>>
             (Bits_kgenr)
             (Tuple2 Bits_pkeyl
                     Bits_skeyl))

(declare-fun __sample-rand-Game_CCA_KEM-Bits_dkeyl
             (SampleId Int)
             Bits_dkeyl)

(declare-fun __sample-rand-Game_CCA_KEM-Bits_kencr
             (SampleId Int)
             Bits_kencr)

(declare-fun __sample-rand-Game_CCA_KEM-Bits_kgenr
             (SampleId Int)
             Bits_kgenr)

(declare-fun __sample-rand-Game_CCA_KEM$side-Bits_dkeyl
             (SampleId Int)
             Bits_dkeyl)

(declare-fun __sample-rand-Game_CCA_KEM$side-Bits_kencr
             (SampleId Int)
             Bits_kencr)

(declare-fun __sample-rand-Game_CCA_KEM$side-Bits_kgenr
             (SampleId Int)
             Bits_kgenr)

(declare-datatype <PackageConsts_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                  ((<mk-pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> Int)
                                                                                                         (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> Int)
                                                                                                         (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> Int)
                                                                                                         (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> Int)
                                                                                                         (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> Int)
                                                                                                         (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> Int))))

(declare-datatype <PackageConsts_Key_<$<!dkeyl!>$>>
                  ((<mk-pkg-consts-Key-<$<!dkeyl!>$>> (<pkg-consts-Key-<$<!dkeyl!>$>-b> Bool)
                                                      (<pkg-consts-Key-<$<!dkeyl!>$>-dkeyl> Int))))

(declare-datatype <PackageConsts_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>>
                  ((<mk-pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pkeyl> Int)
                                                                                (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-skeyl> Int)
                                                                                (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-dkeyl> Int)
                                                                                (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-kctl> Int))))

(declare-datatype <PackageState_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                  ((<mk-pkg-state-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)))

(declare-datatype <PackageState_Key_<$<!dkeyl!>$>>
                  ((<mk-pkg-state-Key-<$<!dkeyl!>$>> (<pkg-state-Key-<$<!dkeyl!>$>-k> (Maybe Bits_dkeyl)))))

(declare-datatype <PackageState_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>>
                  ((<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pk> (Maybe Bits_pkeyl))
                                                                               (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-sk> (Maybe Bits_skeyl))
                                                                               (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-c> (Maybe Bits_kctl)))))

(declare-datatype <TheoremConsts_Game_CCA_KEM$Invariant>
                  ((<mk-theorem-consts-Game_CCA_KEM$Invariant> (<theorem-consts-Game_CCA_KEM$Invariant-dkeyl> Int)
                                                               (<theorem-consts-Game_CCA_KEM$Invariant-kctl> Int)
                                                               (<theorem-consts-Game_CCA_KEM$Invariant-kencr> Int)
                                                               (<theorem-consts-Game_CCA_KEM$Invariant-kgenr> Int)
                                                               (<theorem-consts-Game_CCA_KEM$Invariant-pkeyl> Int)
                                                               (<theorem-consts-Game_CCA_KEM$Invariant-skeyl> Int)
                                                               (<theorem-consts-Game_CCA_KEM$Invariant-b> Bool))))

(declare-datatype <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                  ((<mk-game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-b> Bool)
                                                                                                            (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> Int)
                                                                                                            (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> Int)
                                                                                                            (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> Int)
                                                                                                            (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> Int)
                                                                                                            (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> Int)
                                                                                                            (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> Int))))

(declare-datatype <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                  ((<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <PackageState_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <PackageState_Key_<$<!dkeyl!>$>>)
                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <PackageState_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>>)
                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> Int)
                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> Int)
                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> Int))))

(define-fun <gameconsts-Game_CCA_KEM$Invariant-Game_CCA_KEM>
            ((<theorem-consts> <TheoremConsts_Game_CCA_KEM$Invariant>))
            <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
            (let ((dkeyl (<theorem-consts-Game_CCA_KEM$Invariant-dkeyl> <theorem-consts>))
                  (kctl (<theorem-consts-Game_CCA_KEM$Invariant-kctl> <theorem-consts>))
                  (kencr (<theorem-consts-Game_CCA_KEM$Invariant-kencr> <theorem-consts>))
                  (kgenr (<theorem-consts-Game_CCA_KEM$Invariant-kgenr> <theorem-consts>))
                  (pkeyl (<theorem-consts-Game_CCA_KEM$Invariant-pkeyl> <theorem-consts>))
                  (skeyl (<theorem-consts-Game_CCA_KEM$Invariant-skeyl> <theorem-consts>))
                  (b (<theorem-consts-Game_CCA_KEM$Invariant-b> <theorem-consts>)))
                 (<mk-game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> b
                                                                                                          dkeyl
                                                                                                          kctl
                                                                                                          kencr
                                                                                                          kgenr
                                                                                                          pkeyl
                                                                                                          skeyl)))

(define-fun <gameconsts-Game_CCA_KEM$Invariant-Game_CCA_KEM$side>
            ((<theorem-consts> <TheoremConsts_Game_CCA_KEM$Invariant>))
            <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
            (let ((dkeyl (<theorem-consts-Game_CCA_KEM$Invariant-dkeyl> <theorem-consts>))
                  (kctl (<theorem-consts-Game_CCA_KEM$Invariant-kctl> <theorem-consts>))
                  (kencr (<theorem-consts-Game_CCA_KEM$Invariant-kencr> <theorem-consts>))
                  (kgenr (<theorem-consts-Game_CCA_KEM$Invariant-kgenr> <theorem-consts>))
                  (pkeyl (<theorem-consts-Game_CCA_KEM$Invariant-pkeyl> <theorem-consts>))
                  (skeyl (<theorem-consts-Game_CCA_KEM$Invariant-skeyl> <theorem-consts>))
                  (b (<theorem-consts-Game_CCA_KEM$Invariant-b> <theorem-consts>)))
                 (<mk-game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> b
                                                                                                          dkeyl
                                                                                                          kctl
                                                                                                          kencr
                                                                                                          kgenr
                                                                                                          pkeyl
                                                                                                          skeyl)))

(define-fun <pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM>
            ((<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <PackageConsts_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
            (let ((b (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-b> <game-consts>))
                  (dkeyl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> <game-consts>))
                  (kctl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> <game-consts>))
                  (kencr (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> <game-consts>))
                  (kgenr (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> <game-consts>))
                  (pkeyl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> <game-consts>))
                  (skeyl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> <game-consts>)))
                 (<mk-pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> pkeyl
                                                                                                       skeyl
                                                                                                       dkeyl
                                                                                                       kctl
                                                                                                       kgenr
                                                                                                       kencr)))

(define-fun <pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key>
            ((<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <PackageConsts_Key_<$<!dkeyl!>$>>
            (let ((b (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-b> <game-consts>))
                  (dkeyl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> <game-consts>))
                  (kctl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> <game-consts>))
                  (kencr (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> <game-consts>))
                  (kgenr (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> <game-consts>))
                  (pkeyl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> <game-consts>))
                  (skeyl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> <game-consts>)))
                 (<mk-pkg-consts-Key-<$<!dkeyl!>$>> b
                                                    dkeyl)))

(define-fun <pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM>
            ((<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <PackageConsts_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>>
            (let ((b (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-b> <game-consts>))
                  (dkeyl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> <game-consts>))
                  (kctl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> <game-consts>))
                  (kencr (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> <game-consts>))
                  (kgenr (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> <game-consts>))
                  (pkeyl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> <game-consts>))
                  (skeyl (<game-consts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> <game-consts>)))
                 (<mk-pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pkeyl
                                                                              skeyl
                                                                              dkeyl
                                                                              kctl)))

(declare-datatype <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_GEN>
                  ((<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
                                                                                                                                                                                           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-return-value-or-abort> (ReturnValue (Tuple2 Bits_pkeyl
                                                                                                                                                                                                                                                                                                                                                                                                           Bits_skeyl))))))

(declare-datatype <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_ENCAPS>
                  ((<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
                                                                                                                                                                                              (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-return-value-or-abort> (ReturnValue (Tuple2 Bits_dkeyl
                                                                                                                                                                                                                                                                                                                                                                                                                 Bits_kctl))))))

(declare-datatype <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_DECAPS>
                  ((<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
                                                                                                                                                                                              (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-return-value-or-abort> (ReturnValue Bits_dkeyl)))))

(declare-datatype <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Key_<$<!dkeyl!>$>_SET>
                  ((<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET-game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
                                                                                                                                    (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET-return-value-or-abort> (ReturnValue Empty)))))

(declare-datatype <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Key_<$<!dkeyl!>$>_GET>
                  ((<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET-game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
                                                                                                                                    (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET-return-value-or-abort> (ReturnValue Bits_dkeyl)))))

(declare-datatype <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>
                  ((<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
                                                                                                                                                                 (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> (ReturnValue Bits_pkeyl)))))

(declare-datatype <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_ENCAPS>
                  ((<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS-game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
                                                                                                                                                                 (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS-return-value-or-abort> (ReturnValue Bits_kctl)))))

(declare-datatype <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_DECAPS>
                  ((<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS-game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
                                                                                                                                                                 (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS-return-value-or-abort> (ReturnValue Bits_dkeyl)))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_GEN>
            (let ((pkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (skeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (dkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kctl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kgenr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kencr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>))))
                 (let ((r (__sample-rand-Game_CCA_KEM-Bits_kgenr (sample-id "Scheme_KEM"
                                                                            "KEM_GEN"
                                                                            "kem_gen")
                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>))))
                      (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                            (+ 1
                                                                                                                               (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>))
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                           (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> <mk-pkg-state-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                   (mk-return-value (<<func-kem_gen>> r)))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (pk Bits_pkeyl))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_ENCAPS>
            (let ((pkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (skeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (dkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kctl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kgenr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kencr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>))))
                 (let ((r (__sample-rand-Game_CCA_KEM-Bits_kencr (sample-id "Scheme_KEM"
                                                                            "KEM_ENCAPS"
                                                                            "kem_encaps")
                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>))))
                      (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                            (+ 1
                                                                                                                               (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>))
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                           (let ((k (el2-1 (<<func-kem_encaps>> r
                                                                pk)))
                                 (c (el2-2 (<<func-kem_encaps>> r
                                                                pk))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> <mk-pkg-state-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                           (mk-return-value (mk-tuple2 k
                                                                                                                                                                                                                                       c))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (sk Bits_skeyl)
             (c Bits_kctl))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_DECAPS>
            (let ((pkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (skeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (dkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kctl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kgenr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kencr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>))))
                 (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> <mk-pkg-state-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                            (mk-return-value (<<func-kem_decaps>> sk
                                                                                                                                                                                                                                  c)))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM-Key-Key-<$<!dkeyl!>$>-SET>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (k_ Bits_dkeyl))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Key_<$<!dkeyl!>$>_SET>
            (let ((k (<pkg-state-Key-<$<!dkeyl!>$>-k> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>))))
                 (let ((b (<pkg-consts-Key-<$<!dkeyl!>$>-b> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key> <game-consts>)))
                       (dkeyl (<pkg-consts-Key-<$<!dkeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key> <game-consts>))))
                      (ite (= k
                              (as mk-none
                                  (Maybe Bits_dkeyl)))
                           (ite b
                                (let ((k__ (__sample-rand-Game_CCA_KEM-Bits_dkeyl (sample-id "Key"
                                                                                             "SET"
                                                                                             "1")
                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                     (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                           (+ 1
                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>)))))
                                          (let ((k (mk-some k__)))
                                               (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                  (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                (mk-return-value mk-empty)))))
                                (let ((k (mk-some k_)))
                                     (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                        (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                      (mk-return-value mk-empty))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET> <game-state>
                                                                                                                                                 (as mk-abort
                                                                                                                                                     (ReturnValue Empty))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM-Key-Key-<$<!dkeyl!>$>-GET>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Key_<$<!dkeyl!>$>_GET>
            (let ((k (<pkg-state-Key-<$<!dkeyl!>$>-k> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>))))
                 (let ((b (<pkg-consts-Key-<$<!dkeyl!>$>-b> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key> <game-consts>)))
                       (dkeyl (<pkg-consts-Key-<$<!dkeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key> <game-consts>))))
                      (ite (not (= k
                                   (as mk-none
                                       (Maybe Bits_dkeyl))))
                           (ite (= k
                                   (as mk-none
                                       (Maybe Bits_dkeyl)))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET> <game-state>
                                                                                                                                                 (as mk-abort
                                                                                                                                                     (ReturnValue Bits_dkeyl)))
                                (let ((<unwrap-1> (maybe-get k)))
                                     (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                        (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                      (mk-return-value <unwrap-1>))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET> <game-state>
                                                                                                                                                 (as mk-abort
                                                                                                                                                     (ReturnValue Bits_dkeyl))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>
            (let ((pk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (sk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-sk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (c (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-c> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>))))
                 (let ((pkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (skeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (dkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (kctl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>))))
                      (ite (= sk
                              (as mk-none
                                  (Maybe Bits_skeyl)))
                           (let ((__ret (<oracle-Game_CCA_KEM-Game_CCA_KEM-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN> <game-state>
                                                                                                                                                                                                           <game-consts>)))
                                (ite (= (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-return-value-or-abort> __ret)
                                        (as mk-abort
                                            (ReturnValue (Tuple2 Bits_pkeyl
                                                                 Bits_skeyl))))
                                     (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-game-state> __ret)))
                                          (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                          (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                          (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                      sk
                                                                                                                                                                                                                                                                                                                                      c)
                                                                                                                                                                                                                                                                          (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                          (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                          (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                        (as mk-abort
                                                                                                                                                                                            (ReturnValue Bits_pkeyl))))
                                     (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-game-state> __ret))
                                           (<invoke-result-1> (return-value (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-return-value-or-abort> __ret))))
                                          (let ((pk_ (el2-1 <invoke-result-1>))
                                                (sk_ (el2-2 <invoke-result-1>)))
                                               (let ((pk (mk-some pk_)))
                                                    (let ((sk (mk-some sk_)))
                                                         (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                         (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                     sk
                                                                                                                                                                                                                                                                                                                                                     c)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                       (mk-return-value pk_))))))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                 (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                             sk
                                                                                                                                                                                             c)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN> <game-state>
                                                                                                                                                                              (as mk-abort
                                                                                                                                                                                  (ReturnValue Bits_pkeyl))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_ENCAPS>
            (let ((pk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (sk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-sk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (c (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-c> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>))))
                 (let ((pkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (skeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (dkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (kctl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>))))
                      (ite (not (= pk
                                   (as mk-none
                                       (Maybe Bits_pkeyl))))
                           (ite (= c
                                   (as mk-none
                                       (Maybe Bits_kctl)))
                                (ite (= pk
                                        (as mk-none
                                            (Maybe Bits_pkeyl)))
                                     (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> <game-state>
                                                                                                                                                                                   (as mk-abort
                                                                                                                                                                                       (ReturnValue Bits_kctl)))
                                     (let ((<unwrap-1> (maybe-get pk)))
                                          (let ((__ret (<oracle-Game_CCA_KEM-Game_CCA_KEM-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS> <game-state>
                                                                                                                                                                                                                             <game-consts>
                                                                                                                                                                                                                             <unwrap-1>)))
                                               (ite (= (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-return-value-or-abort> __ret)
                                                       (as mk-abort
                                                           (ReturnValue (Tuple2 Bits_dkeyl
                                                                                Bits_kctl))))
                                                    (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-game-state> __ret)))
                                                         (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                         (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                     sk
                                                                                                                                                                                                                                                                                                                                                     c)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                       (as mk-abort
                                                                                                                                                                                                           (ReturnValue Bits_kctl))))
                                                    (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-game-state> __ret))
                                                          (<invoke-result-1> (return-value (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-return-value-or-abort> __ret))))
                                                         (let ((k (el2-1 <invoke-result-1>))
                                                               (c_ (el2-2 <invoke-result-1>)))
                                                              (let ((c (mk-some c_)))
                                                                   (let ((__ret (<oracle-Game_CCA_KEM-Game_CCA_KEM-Key-Key-<$<!dkeyl!>$>-SET> <game-state>
                                                                                                                                              <game-consts>
                                                                                                                                              k)))
                                                                        (ite (= (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET-return-value-or-abort> __ret)
                                                                                (as mk-abort
                                                                                    (ReturnValue Empty)))
                                                                             (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET-game-state> __ret)))
                                                                                  (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                                              sk
                                                                                                                                                                                                                                                                                                                                                                              c)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                                                (as mk-abort
                                                                                                                                                                                                                                    (ReturnValue Bits_kctl))))
                                                                             (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET-game-state> __ret)))
                                                                                  (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                                              sk
                                                                                                                                                                                                                                                                                                                                                                              c)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                                                (mk-return-value c_))))))))))))
                                (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                      (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                  sk
                                                                                                                                                                                                  c)
                                                                                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                     (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> <game-state>
                                                                                                                                                                                   (as mk-abort
                                                                                                                                                                                       (ReturnValue Bits_kctl)))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                 (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                             sk
                                                                                                                                                                                             c)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> <game-state>
                                                                                                                                                                              (as mk-abort
                                                                                                                                                                                  (ReturnValue Bits_kctl))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (c_ Bits_kctl))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_DECAPS>
            (let ((pk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (sk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-sk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (c (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-c> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>))))
                 (let ((pkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (skeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (dkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (kctl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>))))
                      (ite (not (= sk
                                   (as mk-none
                                       (Maybe Bits_skeyl))))
                           (ite (= c
                                   (as mk-none
                                       (Maybe Bits_kctl)))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <game-state>
                                                                                                                                                                              (as mk-abort
                                                                                                                                                                                  (ReturnValue Bits_dkeyl)))
                                (let ((<unwrap-1> (maybe-get c)))
                                     (ite (not (= c_
                                                  <unwrap-1>))
                                          (ite (= sk
                                                  (as mk-none
                                                      (Maybe Bits_skeyl)))
                                               (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <game-state>
                                                                                                                                                                                             (as mk-abort
                                                                                                                                                                                                 (ReturnValue Bits_dkeyl)))
                                               (let ((<unwrap-2> (maybe-get sk)))
                                                    (let ((__ret (<oracle-Game_CCA_KEM-Game_CCA_KEM-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS> <game-state>
                                                                                                                                                                                                                                       <game-consts>
                                                                                                                                                                                                                                       <unwrap-2>
                                                                                                                                                                                                                                       c_)))
                                                         (ite (= (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-return-value-or-abort> __ret)
                                                                 (as mk-abort
                                                                     (ReturnValue Bits_dkeyl)))
                                                              (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-game-state> __ret)))
                                                                   (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                                   (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                               sk
                                                                                                                                                                                                                                                                                                                                                               c)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                                 (as mk-abort
                                                                                                                                                                                                                     (ReturnValue Bits_dkeyl))))
                                                              (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-game-state> __ret))
                                                                    (k (return-value (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-return-value-or-abort> __ret))))
                                                                   (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                                   (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                               sk
                                                                                                                                                                                                                                                                                                                                                               c)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                                 (mk-return-value k)))))))
                                          (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                            sk
                                                                                                                                                                                                            c)
                                                                                                                                                (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                               (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <game-state>
                                                                                                                                                                                             (as mk-abort
                                                                                                                                                                                                 (ReturnValue Bits_dkeyl)))))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                 (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                             sk
                                                                                                                                                                                             c)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <game-state>
                                                                                                                                                                              (as mk-abort
                                                                                                                                                                                  (ReturnValue Bits_dkeyl))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM$side-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_GEN>
            (let ((pkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (skeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (dkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kctl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kgenr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kencr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>))))
                 (let ((r (__sample-rand-Game_CCA_KEM$side-Bits_kgenr (sample-id "Scheme_KEM"
                                                                                 "KEM_GEN"
                                                                                 "kem_gen")
                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>))))
                      (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                            (+ 1
                                                                                                                               (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>))
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                           (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> <mk-pkg-state-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                     (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                   (mk-return-value (<<func-kem_gen>> r)))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM$side-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (pk Bits_pkeyl))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_ENCAPS>
            (let ((pkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (skeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (dkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kctl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kgenr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kencr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>))))
                 (let ((r (__sample-rand-Game_CCA_KEM$side-Bits_kencr (sample-id "Scheme_KEM"
                                                                                 "KEM_ENCAPS"
                                                                                 "kem_encaps")
                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>))))
                      (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                            (+ 1
                                                                                                                               (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>))
                                                                                                                            (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                           (let ((k (el2-1 (<<func-kem_encaps>> r
                                                                pk)))
                                 (c (el2-2 (<<func-kem_encaps>> r
                                                                pk))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> <mk-pkg-state-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                             (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                           (mk-return-value (mk-tuple2 k
                                                                                                                                                                                                                                       c))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM$side-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (sk Bits_skeyl)
             (c Bits_kctl))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Scheme_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_DECAPS>
            (let ((pkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (skeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (dkeyl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kctl (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kgenr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kgenr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>)))
                  (kencr (<pkg-consts-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-kencr> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM> <game-consts>))))
                 (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> <mk-pkg-state-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                            (mk-return-value (<<func-kem_decaps>> sk
                                                                                                                                                                                                                                  c)))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM$side-Key-Key-<$<!dkeyl!>$>-SET>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (k_ Bits_dkeyl))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Key_<$<!dkeyl!>$>_SET>
            (let ((k (<pkg-state-Key-<$<!dkeyl!>$>-k> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>))))
                 (let ((b (<pkg-consts-Key-<$<!dkeyl!>$>-b> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key> <game-consts>)))
                       (dkeyl (<pkg-consts-Key-<$<!dkeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key> <game-consts>))))
                      (ite (= k
                              (as mk-none
                                  (Maybe Bits_dkeyl)))
                           (ite b
                                (let ((k__ (__sample-rand-Game_CCA_KEM$side-Bits_dkeyl (sample-id "Key"
                                                                                                  "SET"
                                                                                                  "1")
                                                                                       (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                     (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                           (+ 1
                                                                                                                                              (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>)))))
                                          (let ((k (mk-some k__)))
                                               (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                  (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                (mk-return-value mk-empty)))))
                                (let ((k (mk-some k_)))
                                     (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                        (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                      (mk-return-value mk-empty))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET> <game-state>
                                                                                                                                                 (as mk-abort
                                                                                                                                                     (ReturnValue Empty))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM$side-Key-Key-<$<!dkeyl!>$>-GET>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Key_<$<!dkeyl!>$>_GET>
            (let ((k (<pkg-state-Key-<$<!dkeyl!>$>-k> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>))))
                 (let ((b (<pkg-consts-Key-<$<!dkeyl!>$>-b> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key> <game-consts>)))
                       (dkeyl (<pkg-consts-Key-<$<!dkeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key> <game-consts>))))
                      (ite (not (= k
                                   (as mk-none
                                       (Maybe Bits_dkeyl))))
                           (ite (= k
                                   (as mk-none
                                       (Maybe Bits_dkeyl)))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET> <game-state>
                                                                                                                                                 (as mk-abort
                                                                                                                                                     (ReturnValue Bits_dkeyl)))
                                (let ((<unwrap-1> (maybe-get k)))
                                     (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                        (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                        (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                      (mk-return-value <unwrap-1>))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<mk-pkg-state-Key-<$<!dkeyl!>$>> k)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET> <game-state>
                                                                                                                                                 (as mk-abort
                                                                                                                                                     (ReturnValue Bits_dkeyl))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM$side-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>
            (let ((pk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (sk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-sk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (c (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-c> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>))))
                 (let ((pkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (skeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (dkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (kctl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>))))
                      (ite (= sk
                              (as mk-none
                                  (Maybe Bits_skeyl)))
                           (let ((__ret (<oracle-Game_CCA_KEM-Game_CCA_KEM$side-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN> <game-state>
                                                                                                                                                                                                                <game-consts>)))
                                (ite (= (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-return-value-or-abort> __ret)
                                        (as mk-abort
                                            (ReturnValue (Tuple2 Bits_pkeyl
                                                                 Bits_skeyl))))
                                     (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-game-state> __ret)))
                                          (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                          (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                          (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                      sk
                                                                                                                                                                                                                                                                                                                                      c)
                                                                                                                                                                                                                                                                          (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                          (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                          (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                        (as mk-abort
                                                                                                                                                                                            (ReturnValue Bits_pkeyl))))
                                     (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-game-state> __ret))
                                           (<invoke-result-1> (return-value (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_GEN-return-value-or-abort> __ret))))
                                          (let ((pk_ (el2-1 <invoke-result-1>))
                                                (sk_ (el2-2 <invoke-result-1>)))
                                               (let ((pk (mk-some pk_)))
                                                    (let ((sk (mk-some sk_)))
                                                         (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                         (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                     sk
                                                                                                                                                                                                                                                                                                                                                     c)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                       (mk-return-value pk_))))))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                 (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                             sk
                                                                                                                                                                                             c)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN> <game-state>
                                                                                                                                                                              (as mk-abort
                                                                                                                                                                                  (ReturnValue Bits_pkeyl))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM$side-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_ENCAPS>
            (let ((pk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (sk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-sk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (c (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-c> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>))))
                 (let ((pkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (skeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (dkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (kctl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>))))
                      (ite (not (= pk
                                   (as mk-none
                                       (Maybe Bits_pkeyl))))
                           (ite (= c
                                   (as mk-none
                                       (Maybe Bits_kctl)))
                                (ite (= pk
                                        (as mk-none
                                            (Maybe Bits_pkeyl)))
                                     (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> <game-state>
                                                                                                                                                                                   (as mk-abort
                                                                                                                                                                                       (ReturnValue Bits_kctl)))
                                     (let ((<unwrap-1> (maybe-get pk)))
                                          (let ((__ret (<oracle-Game_CCA_KEM-Game_CCA_KEM$side-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS> <game-state>
                                                                                                                                                                                                                                  <game-consts>
                                                                                                                                                                                                                                  <unwrap-1>)))
                                               (ite (= (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-return-value-or-abort> __ret)
                                                       (as mk-abort
                                                           (ReturnValue (Tuple2 Bits_dkeyl
                                                                                Bits_kctl))))
                                                    (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-game-state> __ret)))
                                                         (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                         (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                     sk
                                                                                                                                                                                                                                                                                                                                                     c)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                         (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                       (as mk-abort
                                                                                                                                                                                                           (ReturnValue Bits_kctl))))
                                                    (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-game-state> __ret))
                                                          (<invoke-result-1> (return-value (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_ENCAPS-return-value-or-abort> __ret))))
                                                         (let ((k (el2-1 <invoke-result-1>))
                                                               (c_ (el2-2 <invoke-result-1>)))
                                                              (let ((c (mk-some c_)))
                                                                   (let ((__ret (<oracle-Game_CCA_KEM-Game_CCA_KEM$side-Key-Key-<$<!dkeyl!>$>-SET> <game-state>
                                                                                                                                                   <game-consts>
                                                                                                                                                   k)))
                                                                        (ite (= (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET-return-value-or-abort> __ret)
                                                                                (as mk-abort
                                                                                    (ReturnValue Empty)))
                                                                             (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET-game-state> __ret)))
                                                                                  (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                                              sk
                                                                                                                                                                                                                                                                                                                                                                              c)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                                                (as mk-abort
                                                                                                                                                                                                                                    (ReturnValue Bits_kctl))))
                                                                             (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-SET-game-state> __ret)))
                                                                                  (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                                              sk
                                                                                                                                                                                                                                                                                                                                                                              c)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                                                  (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                                                (mk-return-value c_))))))))))))
                                (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                      (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                  sk
                                                                                                                                                                                                  c)
                                                                                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                      (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                     (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> <game-state>
                                                                                                                                                                                   (as mk-abort
                                                                                                                                                                                       (ReturnValue Bits_kctl)))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                 (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                             sk
                                                                                                                                                                                             c)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> <game-state>
                                                                                                                                                                              (as mk-abort
                                                                                                                                                                                  (ReturnValue Bits_kctl))))))))

(define-fun <oracle-Game_CCA_KEM-Game_CCA_KEM$side-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS>
            ((<game-state> <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (<game-consts> <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (c_ Bits_kctl))
            <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_DECAPS>
            (let ((pk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (sk (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-sk> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>)))
                  (c (<pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-c> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-KEM> <game-state>))))
                 (let ((pkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-pkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (skeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-skeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (dkeyl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-dkeyl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>)))
                       (kctl (<pkg-consts-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-kctl> (<pkgconsts-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM> <game-consts>))))
                      (ite (not (= sk
                                   (as mk-none
                                       (Maybe Bits_skeyl))))
                           (ite (= c
                                   (as mk-none
                                       (Maybe Bits_kctl)))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <game-state>
                                                                                                                                                                              (as mk-abort
                                                                                                                                                                                  (ReturnValue Bits_dkeyl)))
                                (let ((<unwrap-1> (maybe-get c)))
                                     (ite (not (= c_
                                                  <unwrap-1>))
                                          (ite (= sk
                                                  (as mk-none
                                                      (Maybe Bits_skeyl)))
                                               (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <game-state>
                                                                                                                                                                                             (as mk-abort
                                                                                                                                                                                                 (ReturnValue Bits_dkeyl)))
                                               (let ((<unwrap-2> (maybe-get sk)))
                                                    (let ((__ret (<oracle-Game_CCA_KEM-Game_CCA_KEM$side-Scheme_KEM-Scheme_KEM-<$<!dkeyl!><!kctl!><!kem_decaps!><!kem_encaps!><!kem_gen!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS> <game-state>
                                                                                                                                                                                                                                            <game-consts>
                                                                                                                                                                                                                                            <unwrap-2>
                                                                                                                                                                                                                                            c_)))
                                                         (ite (= (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-return-value-or-abort> __ret)
                                                                 (as mk-abort
                                                                     (ReturnValue Bits_dkeyl)))
                                                              (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-game-state> __ret)))
                                                                   (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                                   (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                               sk
                                                                                                                                                                                                                                                                                                                                                               c)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                                 (as mk-abort
                                                                                                                                                                                                                     (ReturnValue Bits_dkeyl))))
                                                              (let ((<game-state> (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-game-state> __ret))
                                                                    (k (return-value (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Scheme_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM_DECAPS-return-value-or-abort> __ret))))
                                                                   (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                                                                                                                                                                   (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                                                                                                                                                                               sk
                                                                                                                                                                                                                                                                                                                                                               c)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                                                                                                                                                                   (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))
                                                                                                                                                                                                                 (mk-return-value k)))))))
                                          (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                                (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                                (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                                            sk
                                                                                                                                                                                                            c)
                                                                                                                                                (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                                (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                                (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                               (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <game-state>
                                                                                                                                                                                             (as mk-abort
                                                                                                                                                                                                 (ReturnValue Bits_dkeyl)))))))
                           (let ((<game-state> (<mk-game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>> (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Scheme_KEM> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-pkgstate-Key> <game-state>)
                                                                                                                                 (<mk-pkg-state-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>> pk
                                                                                                                                                                                             sk
                                                                                                                                                                                             c)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <game-state>)
                                                                                                                                 (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <game-state>))))
                                (<mk-oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <game-state>
                                                                                                                                                                              (as mk-abort
                                                                                                                                                                                  (ReturnValue Bits_dkeyl))))))))

(declare-const <<game-state-Game_CCA_KEM-old>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(declare-const <<game-state-Game_CCA_KEM$side-old>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(declare-const <<theorem-consts>>
               <TheoremConsts_Game_CCA_KEM$Invariant>)

(define-fun <<game-consts-Game_CCA_KEM>>
            ()
            <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
            (<gameconsts-Game_CCA_KEM$Invariant-Game_CCA_KEM> <<theorem-consts>>))

(define-fun <<game-consts-Game_CCA_KEM$side>>
            ()
            <GameConsts_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>
            (<gameconsts-Game_CCA_KEM$Invariant-Game_CCA_KEM$side> <<theorem-consts>>))

(declare-const <arg-Game_CCA_KEM-DECAPS-c_>
               Bits_kctl)

(declare-const <return-Game_CCA_KEM-KEMGEN>
               <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>)

(assert (= <return-Game_CCA_KEM-KEMGEN>
           (<oracle-Game_CCA_KEM-Game_CCA_KEM-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN> <<game-state-Game_CCA_KEM-old>>
                                                                                                      <<game-consts-Game_CCA_KEM>>)))

(declare-const return-value-Game_CCA_KEM-KEM-KEMGEN
               (ReturnValue Bits_pkeyl))

(assert (= return-value-Game_CCA_KEM-KEM-KEMGEN
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> <return-Game_CCA_KEM-KEMGEN>)))

(declare-const <return-is-abort-Game_CCA_KEM-KEM-KEMGEN>
               Bool)

(assert (= <return-is-abort-Game_CCA_KEM-KEM-KEMGEN>
           (match return-value-Game_CCA_KEM-KEM-KEMGEN
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Game_CCA_KEM-new-KEMGEN>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(assert (= <<game-state-Game_CCA_KEM-new-KEMGEN>>
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-game-state> <return-Game_CCA_KEM-KEMGEN>)))

(declare-const <return-Game_CCA_KEM-ENCAPS>
               <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_ENCAPS>)

(assert (= <return-Game_CCA_KEM-ENCAPS>
           (<oracle-Game_CCA_KEM-Game_CCA_KEM-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> <<game-state-Game_CCA_KEM-old>>
                                                                                                      <<game-consts-Game_CCA_KEM>>)))

(declare-const return-value-Game_CCA_KEM-KEM-ENCAPS
               (ReturnValue Bits_kctl))

(assert (= return-value-Game_CCA_KEM-KEM-ENCAPS
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS-return-value-or-abort> <return-Game_CCA_KEM-ENCAPS>)))

(declare-const <return-is-abort-Game_CCA_KEM-KEM-ENCAPS>
               Bool)

(assert (= <return-is-abort-Game_CCA_KEM-KEM-ENCAPS>
           (match return-value-Game_CCA_KEM-KEM-ENCAPS
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Game_CCA_KEM-new-ENCAPS>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(assert (= <<game-state-Game_CCA_KEM-new-ENCAPS>>
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS-game-state> <return-Game_CCA_KEM-ENCAPS>)))

(declare-const <return-Game_CCA_KEM-DECAPS>
               <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_DECAPS>)

(assert (= <return-Game_CCA_KEM-DECAPS>
           (<oracle-Game_CCA_KEM-Game_CCA_KEM-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <<game-state-Game_CCA_KEM-old>>
                                                                                                      <<game-consts-Game_CCA_KEM>>
                                                                                                      <arg-Game_CCA_KEM-DECAPS-c_>)))

(declare-const return-value-Game_CCA_KEM-KEM-DECAPS
               (ReturnValue Bits_dkeyl))

(assert (= return-value-Game_CCA_KEM-KEM-DECAPS
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS-return-value-or-abort> <return-Game_CCA_KEM-DECAPS>)))

(declare-const <return-is-abort-Game_CCA_KEM-KEM-DECAPS>
               Bool)

(assert (= <return-is-abort-Game_CCA_KEM-KEM-DECAPS>
           (match return-value-Game_CCA_KEM-KEM-DECAPS
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Game_CCA_KEM-new-DECAPS>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(assert (= <<game-state-Game_CCA_KEM-new-DECAPS>>
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS-game-state> <return-Game_CCA_KEM-DECAPS>)))

(declare-const <return-Game_CCA_KEM-GET>
               <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Key_<$<!dkeyl!>$>_GET>)

(assert (= <return-Game_CCA_KEM-GET>
           (<oracle-Game_CCA_KEM-Game_CCA_KEM-Key-Key-<$<!dkeyl!>$>-GET> <<game-state-Game_CCA_KEM-old>>
                                                                         <<game-consts-Game_CCA_KEM>>)))

(declare-const return-value-Game_CCA_KEM-Key-GET
               (ReturnValue Bits_dkeyl))

(assert (= return-value-Game_CCA_KEM-Key-GET
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET-return-value-or-abort> <return-Game_CCA_KEM-GET>)))

(declare-const <return-is-abort-Game_CCA_KEM-Key-GET>
               Bool)

(assert (= <return-is-abort-Game_CCA_KEM-Key-GET>
           (match return-value-Game_CCA_KEM-Key-GET
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Game_CCA_KEM-new-GET>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(assert (= <<game-state-Game_CCA_KEM-new-GET>>
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET-game-state> <return-Game_CCA_KEM-GET>)))

(declare-const <return-Game_CCA_KEM$side-KEMGEN>
               <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>)

(assert (= <return-Game_CCA_KEM$side-KEMGEN>
           (<oracle-Game_CCA_KEM-Game_CCA_KEM$side-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN> <<game-state-Game_CCA_KEM$side-old>>
                                                                                                           <<game-consts-Game_CCA_KEM$side>>)))

(declare-const return-value-Game_CCA_KEM$side-KEM-KEMGEN
               (ReturnValue Bits_pkeyl))

(assert (= return-value-Game_CCA_KEM$side-KEM-KEMGEN
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> <return-Game_CCA_KEM$side-KEMGEN>)))

(declare-const <return-is-abort-Game_CCA_KEM$side-KEM-KEMGEN>
               Bool)

(assert (= <return-is-abort-Game_CCA_KEM$side-KEM-KEMGEN>
           (match return-value-Game_CCA_KEM$side-KEM-KEMGEN
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Game_CCA_KEM$side-new-KEMGEN>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(assert (= <<game-state-Game_CCA_KEM$side-new-KEMGEN>>
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-game-state> <return-Game_CCA_KEM$side-KEMGEN>)))

(declare-const <return-Game_CCA_KEM$side-ENCAPS>
               <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_ENCAPS>)

(assert (= <return-Game_CCA_KEM$side-ENCAPS>
           (<oracle-Game_CCA_KEM-Game_CCA_KEM$side-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS> <<game-state-Game_CCA_KEM$side-old>>
                                                                                                           <<game-consts-Game_CCA_KEM$side>>)))

(declare-const return-value-Game_CCA_KEM$side-KEM-ENCAPS
               (ReturnValue Bits_kctl))

(assert (= return-value-Game_CCA_KEM$side-KEM-ENCAPS
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS-return-value-or-abort> <return-Game_CCA_KEM$side-ENCAPS>)))

(declare-const <return-is-abort-Game_CCA_KEM$side-KEM-ENCAPS>
               Bool)

(assert (= <return-is-abort-Game_CCA_KEM$side-KEM-ENCAPS>
           (match return-value-Game_CCA_KEM$side-KEM-ENCAPS
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Game_CCA_KEM$side-new-ENCAPS>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(assert (= <<game-state-Game_CCA_KEM$side-new-ENCAPS>>
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-ENCAPS-game-state> <return-Game_CCA_KEM$side-ENCAPS>)))

(declare-const <return-Game_CCA_KEM$side-DECAPS>
               <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_DECAPS>)

(assert (= <return-Game_CCA_KEM$side-DECAPS>
           (<oracle-Game_CCA_KEM-Game_CCA_KEM$side-KEM-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS> <<game-state-Game_CCA_KEM$side-old>>
                                                                                                           <<game-consts-Game_CCA_KEM$side>>
                                                                                                           <arg-Game_CCA_KEM-DECAPS-c_>)))

(declare-const return-value-Game_CCA_KEM$side-KEM-DECAPS
               (ReturnValue Bits_dkeyl))

(assert (= return-value-Game_CCA_KEM$side-KEM-DECAPS
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS-return-value-or-abort> <return-Game_CCA_KEM$side-DECAPS>)))

(declare-const <return-is-abort-Game_CCA_KEM$side-KEM-DECAPS>
               Bool)

(assert (= <return-is-abort-Game_CCA_KEM$side-KEM-DECAPS>
           (match return-value-Game_CCA_KEM$side-KEM-DECAPS
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Game_CCA_KEM$side-new-DECAPS>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(assert (= <<game-state-Game_CCA_KEM$side-new-DECAPS>>
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-DECAPS-game-state> <return-Game_CCA_KEM$side-DECAPS>)))

(declare-const <return-Game_CCA_KEM$side-GET>
               <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_Key_<$<!dkeyl!>$>_GET>)

(assert (= <return-Game_CCA_KEM$side-GET>
           (<oracle-Game_CCA_KEM-Game_CCA_KEM$side-Key-Key-<$<!dkeyl!>$>-GET> <<game-state-Game_CCA_KEM$side-old>>
                                                                              <<game-consts-Game_CCA_KEM$side>>)))

(declare-const return-value-Game_CCA_KEM$side-Key-GET
               (ReturnValue Bits_dkeyl))

(assert (= return-value-Game_CCA_KEM$side-Key-GET
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET-return-value-or-abort> <return-Game_CCA_KEM$side-GET>)))

(declare-const <return-is-abort-Game_CCA_KEM$side-Key-GET>
               Bool)

(assert (= <return-is-abort-Game_CCA_KEM$side-Key-GET>
           (match return-value-Game_CCA_KEM$side-Key-GET
                  (((mk-return-value returnvalue)
                    false)
                   (mk-abort true)))))

(declare-const <<game-state-Game_CCA_KEM$side-new-GET>>
               <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)

(assert (= <<game-state-Game_CCA_KEM$side-new-GET>>
           (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-Key-<$<!dkeyl!>$>-GET-game-state> <return-Game_CCA_KEM$side-GET>)))

(declare-const randctr-Game_CCA_KEM-0
               Int)

(assert (= randctr-Game_CCA_KEM-0
           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <<game-state-Game_CCA_KEM-old>>)))

(assert (= randctr-Game_CCA_KEM-0
           0))

(declare-const randctr-Game_CCA_KEM-1
               Int)

(assert (= randctr-Game_CCA_KEM-1
           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <<game-state-Game_CCA_KEM-old>>)))

(assert (= randctr-Game_CCA_KEM-1
           0))

(declare-const randctr-Game_CCA_KEM-2
               Int)

(assert (= randctr-Game_CCA_KEM-2
           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <<game-state-Game_CCA_KEM-old>>)))

(assert (= randctr-Game_CCA_KEM-2
           0))

(declare-const randctr-Game_CCA_KEM$side-0
               Int)

(assert (= randctr-Game_CCA_KEM$side-0
           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_GEN-kem_gen> <<game-state-Game_CCA_KEM$side-old>>)))

(assert (= randctr-Game_CCA_KEM$side-0
           0))

(declare-const randctr-Game_CCA_KEM$side-1
               Int)

(assert (= randctr-Game_CCA_KEM$side-1
           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Scheme_KEM-KEM_ENCAPS-kem_encaps> <<game-state-Game_CCA_KEM$side-old>>)))

(assert (= randctr-Game_CCA_KEM$side-1
           0))

(declare-const randctr-Game_CCA_KEM$side-2
               Int)

(assert (= randctr-Game_CCA_KEM$side-2
           (<game-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-rand-Key-SET-1> <<game-state-Game_CCA_KEM$side-old>>)))

(assert (= randctr-Game_CCA_KEM$side-2
           0))

(define-fun randomness-mapping-KEMGEN
            ((sample-id-0 SampleId)
             (sample-id-1 SampleId)
             (offset-0 Int)
             (offset-1 Int))
            Bool
            false)

(declare-const <equal-aborts>
               Bool)

(assert (= <equal-aborts>
           (= (match return-value-Game_CCA_KEM-KEM-KEMGEN
                     (((mk-return-value returnvalue)
                       false)
                      (mk-abort true)))
              (match return-value-Game_CCA_KEM$side-KEM-KEMGEN
                     (((mk-return-value returnvalue)
                       false)
                      (mk-abort true))))))

(declare-const <no-aborts>
               Bool)

(assert (= <no-aborts>
           (and (not (match return-value-Game_CCA_KEM-KEM-KEMGEN
                            (((mk-return-value returnvalue)
                              false)
                             (mk-abort true))))
                (not (match return-value-Game_CCA_KEM$side-KEM-KEMGEN
                            (((mk-return-value returnvalue)
                              false)
                             (mk-abort true)))))))

(declare-const <same-outputs>
               Bool)

(assert (= <same-outputs>
           (= return-value-Game_CCA_KEM-KEM-KEMGEN
              return-value-Game_CCA_KEM$side-KEM-KEMGEN)))

(define-fun general-relation!equal-aborts!KEMGEN!
            ((old-state-left <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (old-state-right <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (return-left <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>)
             (return-right <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>))
            Bool
            (let ((return-value-left (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> return-left))
                  (return-value-right (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> return-right)))
                 (= ((_ is
                        mk-abort)
                     return-value-left)
                    ((_ is
                        mk-abort)
                     return-value-right))))

(define-fun general-relation!left-no-abort!KEMGEN!
            ((old-state-left <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (old-state-right <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (return-left <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>)
             (return-right <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>))
            Bool
            (not ((_ is
                     mk-abort)
                  (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> return-left))))

(define-fun general-relation!right-no-abort!KEMGEN!
            ((old-state-left <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (old-state-right <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (return-left <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>)
             (return-right <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>))
            Bool
            (not ((_ is
                     mk-abort)
                  (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> return-right))))

(define-fun general-relation!no-abort!KEMGEN!
            ((old-state-left <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (old-state-right <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (return-left <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>)
             (return-right <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>))
            Bool
            (and (not ((_ is
                          mk-abort)
                       (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> return-left)))
                 (not ((_ is
                          mk-abort)
                       (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> return-right)))))

(define-fun general-relation!same-output!KEMGEN!
            ((old-state-left <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (old-state-right <GameState_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>>)
             (return-left <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>)
             (return-right <OracleReturn_Game_CCA_KEM_<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>_KEM_<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>_KEMGEN>))
            Bool
            (= (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> return-left)
               (<oracle-return-Game_CCA_KEM-<$<!dkeyl!><!kctl!><!kencr!><!kgenr!><!pkeyl!><!skeyl!>$>-KEM-<$<!dkeyl!><!kctl!><!pkeyl!><!skeyl!>$>-KEMGEN-return-value-or-abort> return-right)))

;;  the side invariants on the old state 

