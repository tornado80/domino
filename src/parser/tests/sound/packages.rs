// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::{
    parser::{
        common::HandleTypeError,
        error::{
            IllegalSampleTypeError, MissingReturnError, NoSuchTypeError, ParseNonTupleError,
            TypeMismatchError, TypeParameterOperationError, UndefinedIdentifierError,
            WrongArgumentCountInInvocationError,
        },
        package::{ParseExpressionError, ParsePackageError},
        tests::{packages, slice_source_span},
    },
    types::{CountSpec, Type, TypeKind},
};

#[test]
fn missing_return() {
    let err = packages::parse_file_fails("missing-return.ssp");
    dbg!(&err);
    assert!(matches!(
        err,
        ParsePackageError::MissingReturn(MissingReturnError { .. })
    ))
}

#[test]
fn undefined_type_in_pkg_params() {
    let err = packages::parse_file_fails("bad_param_type.ssp");
    assert!(
        matches!(err, ParsePackageError::HandleType(HandleTypeError::NoSuchType(NoSuchTypeError {
                type_name,
                ..
            }))
            if &type_name == "ThisTypeDoesNotExist"
        )
    )
}

#[test]
fn undefined_type_in_pkg_state() {
    let err = packages::parse_file_fails("bad_state_type.ssp");
    assert!(
        matches!(err, ParsePackageError::HandleType(HandleTypeError::NoSuchType(NoSuchTypeError {
                type_name,
                ..
            }))
            if &type_name == "ThisTypeDoesNotExist"
        )
    )
}

#[test]
fn illegal_sample_type() {
    let err = packages::parse_file_fails("IllegalSampleType.pkg.ssp");
    assert!(
        matches!(
            &err,
            ParsePackageError::IllegalSampleType(IllegalSampleTypeError { type_name, .. })
                if type_name.starts_with("Maybe(")
        ),
        "expected IllegalSampleType error, got {err:?}"
    )
}

#[test]
fn parse_int_as_tuple() {
    let err = packages::parse_file_fails("ErrParseTuple.pkg.ssp");

    match err {
        ParsePackageError::ParseNonTuple(ParseNonTupleError { got, .. }) => {
            assert_eq!(got, Type::integer());
        }
        other => {
            let msg = format!("expected a different error; got {other:?}");
            let report = miette::Report::new(other);
            panic!("{msg}, which looks like this:\n{report:?}")
        }
    }
}

#[test]
fn type_mismatch_in_assignment_to_statevar() {
    let err = packages::parse_file_fails("state_assignment_type_mismatch.ssp");

    match err {
        ParsePackageError::ParseExpression(ParseExpressionError::TypeMismatch(
            TypeMismatchError {
                at,
                expected,
                got,
                source_code,
            },
        )) => {
            assert_eq!(expected, Type::integer());
            assert_eq!(got, Type::boolean());
            assert_eq!(slice_source_span(&source_code, &at), "false");
        }
        other => {
            let msg = format!("expected a different error; got {other:?}");
            let report = miette::Report::new(other);
            panic!("{msg}, which looks like this:\n{report:?}")
        }
    };
}

#[test]
fn wrong_return_type_fails() {
    let err = packages::parse_file_fails("tiny_bad1.ssp");

    assert!(
        matches!(
            &err,
            ParsePackageError::ParseExpression(ParseExpressionError::TypeMismatch(
                TypeMismatchError {
                     expected,
                     got,
                    ..
                }
            )) if matches!(expected.kind(), TypeKind::String) && matches!(got.kind(), TypeKind::Integer)
        ),
        "expected a different error, got {err:#?}"
    )
}

#[test]
fn missing_identifier_fails() {
    let err = packages::parse_file_fails("tiny_bad2.ssp");

    assert!(matches!(
        err,
        ParsePackageError::ParseExpression(ParseExpressionError::UndefinedIdentifier(
                UndefinedIdentifierError { ref ident_name, .. }
        )) if ident_name.as_str() == "n"

    ));

    println!("{:?}", miette::Report::new(err));
}

#[test]
fn bad_add_fails_1() {
    let err = packages::parse_file_fails("tiny_bad3.ssp");

    assert!(
        matches!(
            &err,
            ParsePackageError::ParseExpression(ParseExpressionError::TypeMismatch(
                    TypeMismatchError {
                        expected,
                        got,
                        ref at,
                        ref source_code,
                    }
                )) if slice_source_span(source_code, at) == "true"
                    && matches!(expected.kind(), TypeKind::Integer)
                    && matches!(got.kind(),  TypeKind::Boolean)
        ),
        "got: {err:#?}"
    );

    println!("{:?}", miette::Report::new(err));
}

#[test]
fn bad_add_fails_2() {
    let err = packages::parse_file_fails("tiny_bad4.ssp");

    assert!(
        matches!(
            &err,
            ParsePackageError::ParseExpression(ParseExpressionError::TypeMismatch(
                    TypeMismatchError {
                        expected,
                        got,
                        ref at,
                        ref source_code,
                    }
            )) if slice_source_span(source_code, at) == "true"
                && matches!(expected.kind(), TypeKind::Integer)
                && matches!(got.kind(),  TypeKind::Boolean)
        ),
        "got: {err:#?}"
    );

    println!("{:?}", miette::Report::new(err));
}

#[test]
fn bad_add_fails_3() {
    let err = packages::parse_file_fails("tiny_bad5.ssp");

    assert!(
        matches!(
            &err,
            ParsePackageError::ParseExpression(ParseExpressionError::TypeMismatch(
                    TypeMismatchError {
                        expected,
                        got,
                        ref at,
                        ref source_code,
                    }
            )) if slice_source_span(source_code, at) == "true"
                && matches!(expected.kind(), TypeKind::Integer)
                && matches!(got.kind(),  TypeKind::Boolean)
        ),
        "got: {err:#?}"
    );

    println!("{:?}", miette::Report::new(err));
}

#[test]
fn bad_add_fails_4() {
    let err = packages::parse_file_fails("tiny_bad6.ssp");

    assert!(
        matches!(
            &err,
            ParsePackageError::ParseExpression(ParseExpressionError::TypeMismatch(
                    TypeMismatchError {
                        expected,
                        got,
                        ref at,
                        ref source_code,
                    }
            )) if slice_source_span(source_code, at) == "(3 + 2)"
                && matches!(expected.kind(), TypeKind::Boolean)
                && matches!(got.kind(),  TypeKind::Integer)
        ),
        "got: {err:#?}",
        //err = miette::Report::new(err),
    );

    println!("{:?}", miette::Report::new(err));
}

#[test]
fn loop_start_non_integer_fails() {
    let err = packages::parse_file_fails("EmptyLoopStartNonIntegerFails.pkg.ssp");

    assert!(matches!(
            &err,
            ParsePackageError::ParseExpression(ParseExpressionError::TypeMismatch(
                TypeMismatchError {
                    expected,
                    got,
                    ..
                }
            ))  if matches!(expected.kind(), TypeKind::Integer)
                && matches!(got.kind(),  TypeKind::Bits(countspec)
                    if matches!(countspec, CountSpec::Identifier(ident)
                        if ident.ident_ref() == "n"))
    ));
}

#[test]
fn loop_end_non_integer_fails() {
    let err = packages::parse_file_fails("EmptyLoopEndNonIntegerFails.pkg.ssp");

    assert!(matches!(
            &err,
            ParsePackageError::ParseExpression(ParseExpressionError::TypeMismatch(
                TypeMismatchError {
                    expected,
                    got,
                    ..
                }
            ))  if matches!(expected.kind(),  TypeKind::Integer)
                && matches!(got.kind(), TypeKind::Bits(countspec)
                    if matches!(countspec, CountSpec::Identifier(ident)
                        if ident.ident_ref() == "n"))));
}

#[test]
fn invoke_wrong_argument_types() {
    let err = packages::parse_file_fails("InvokeWrongArgumentTypes.ssp");

    assert!(
        matches!(
            &err,
            ParsePackageError::ParseExpression(ParseExpressionError::TypeMismatch(
                TypeMismatchError {
                    expected,
                    got,
                    ..
                }
            ))  if matches!(expected.kind(),  TypeKind::Integer)
                && matches!(got.kind(), TypeKind::Bits(_))
        ),
        "{:?}",
        miette::Report::new(err)
    );
}

#[test]
fn invoke_wrong_argument_count() {
    let err = packages::parse_file_fails("InvokeWrongArgumentCount.ssp");

    assert!(
        matches!(
            &err,
            ParsePackageError::WrongArgumentCountInInvocation(
                WrongArgumentCountInInvocationError {
                    expected_num: 2,
                    got_num: 1,
                    ..
                }
            )
        ),
        "{:?}",
        miette::Report::new(err)
    );
}

/// Parses `body` as an oracle of a package with type parameter `T` and returns the
/// type-parameter error it must give.
fn type_parameter_operation_error(body: &str) -> TypeParameterOperationError {
    let code = format!(
        "package P {{\n    types {{\n        T\n    }}\n\n    oracle O(x: T, y: T) -> Bool {{\n        {body}\n    }}\n}}\n"
    );
    match packages::parse_fails(&code, "P.pkg.ssp") {
        ParsePackageError::ParseExpression(ParseExpressionError::TypeParameterOperation(err)) => {
            err
        }
        other => panic!("expected a type parameter operation error, got {other:?}"),
    }
}

#[test]
fn an_ordering_on_a_type_parameter_is_rejected_with_the_parameter_name() {
    let err = type_parameter_operation_error("return (x < y);");

    assert_eq!((err.operation, err.type_param.as_str()), ("<", "T"));
    let declared_at = err.declared_at.expect("the declaration of T has a label");
    assert_eq!(slice_source_span(&err.source_code, &declared_at), "T");
    assert_eq!(slice_source_span(&err.source_code, &err.at), "x");
}

#[test]
fn each_arithmetic_and_ordering_operation_on_a_type_parameter_is_rejected() {
    let cases = [
        ("return ((x + y) == x);", "+"),
        ("return ((x - y) == x);", "-"),
        ("return ((x * y) == x);", "*"),
        ("return ((x / y) == x);", "/"),
        ("return (x > y);", ">"),
        ("return (x <= y);", "<="),
        ("return (x >= y);", ">="),
        ("return (1 < x);", "<"),
        ("return (x and true);", "and"),
        ("return (true or x);", "or"),
        ("return (x xor true);", "xor"),
        ("return not x;", "not"),
        ("for i: 0 <= i < x { } return true;", "for"),
    ];

    let operations: Vec<_> = cases
        .iter()
        .map(|(body, _)| type_parameter_operation_error(body).operation)
        .collect();

    assert_eq!(
        operations,
        ["+", "-", "*", "/", ">", "<=", ">=", "<", "and", "or", "xor", "not", "for"]
    );
}
