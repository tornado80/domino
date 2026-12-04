// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::{
    parser::{
        composition::ParseGameError,
        error::{
            DuplicateEdgeDefinitionError, IdentifierAlreadyDeclaredError,
            MissingEdgeForImportedOracleError, MissingPackageParameterDefinitionError,
            TypeMismatchError, UndefinedOracleError, UnusedEdgeError,
        },
        package::ParseExpressionError,
        tests::{games, packages, slice_source_span},
    },
    types::{CountSpec, Type, TypeKind},
};
use std::{collections::HashMap, iter::FromIterator as _};

#[test]
fn type_mismatch_in_game_params() {
    let (name, pkg) = packages::parse_file("tiny.ssp");
    let pkg_map = HashMap::from_iter(vec![(name, pkg.clone())]);
    let err = games::parse_file_fails("small_mistyped.ssp", &pkg_map);

    assert!(matches!(
        &err,
        ParseGameError::ParseExpression(ParseExpressionError::TypeMismatch(
            TypeMismatchError {
                at,
                expected,
                got,
                source_code,
            }
        )) if &source_code.inner()[at.offset()..(at.offset()+at.len())] == "n"
        && matches!(expected.kind(),TypeKind::Integer)
        && matches!(got.kind(), TypeKind::Boolean)
    ));

    let report = miette::Report::new(err);
    println!("{report:?}");
}

#[test]
fn missing_game_params_block() {
    let (name, pkg) = packages::parse_file("tiny.ssp");
    let pkg_map = HashMap::from_iter(vec![(name, pkg.clone())]);
    let err = games::parse_file_fails("small_noparams.ssp", &pkg_map);

    assert!(
        matches!(
            &err,
            ParseGameError::MissingPackageParameterDefinition( MissingPackageParameterDefinitionError {
                pkg_name,
                pkg_inst_name,
                missing_params_vec,
                missing_params,
                ..
            }) if pkg_inst_name == "tiny_instance"
                    && pkg_name == "TinyPkg"
                    && missing_params == "n"
                    && missing_params_vec.len() == 1
                    && missing_params_vec[0] == "n"
        ),
        "got instead:\n{err:?}",
        //err = err,
        err = miette::Report::new(err)
    );

    let report = miette::Report::new(err);
    println!("{report:?}");
}
#[test]
fn missing_game_empty_block() {
    let (name, pkg) = packages::parse_file("tiny.ssp");
    let pkg_map = HashMap::from_iter(vec![(name, pkg.clone())]);
    let err = games::parse_file_fails("small_emptyparams.ssp", &pkg_map);

    assert!(
        matches!(
            &err,
            ParseGameError::MissingPackageParameterDefinition( MissingPackageParameterDefinitionError {
                pkg_name,
                pkg_inst_name,
                missing_params_vec,
                missing_params,
                ..
            }) if pkg_inst_name == "tiny_instance"
                    && pkg_name == "TinyPkg"
                    && missing_params == "n"
                    && missing_params_vec.len() == 1
                    && missing_params_vec[0] == "n"
        ),
        "got instead:\n{err:?}",
        //err = err,
        err = miette::Report::new(err)
    );

    let report = miette::Report::new(err);
    println!("{report:?}");
}

#[test]
fn param_wrong_type() {
    let pkgs = packages::parse_files(&["PRF.pkg.ssp", "KeyReal.pkg.ssp", "Enc.pkg.ssp"]);
    let err = games::parse_file_fails("Game-param-wrong-type-should-fail.comp.ssp", &pkgs);

    let ParseGameError::ParseExpression(ParseExpressionError::TypeMismatch(err)) = &err else {
        panic!("expected different error, got {err}");
    };

    assert_eq!(err.expected, Type::integer());
    assert!(
        matches!(&err.got.kind(), TypeKind::Bits(countspec) if matches!(countspec, CountSpec::Identifier(ident) if ident.ident_ref() == "n"  ))
    );
}

#[test]
fn oracle_missing_edge_for_imported_oracle() {
    let pkgs = packages::parse_files(&["PRF.pkg.ssp", "KeyReal.pkg.ssp", "Enc.pkg.ssp"]);
    let err = games::parse_file_fails("Game-missing-edge-should-fail.comp.ssp", &pkgs);

    assert!(
        matches!(
            &err,
            ParseGameError::MissingEdgeForImportedOracle(MissingEdgeForImportedOracleError {
                pkg_inst_name,
                pkg_name,
                oracle_name,
                ..
            }) if pkg_inst_name == "Enc" && pkg_name == "Enc" && oracle_name == "Get"
        ),
        "got instead:\n{err:?}",
        //err = err,
        err = miette::Report::new(err)
    );

    let report = miette::Report::new(err);
    println!("{report:?}");
}

#[test]
fn oracle_imported_twice() {
    let pkgs = packages::parse_files(&["PRF.pkg.ssp", "KeyReal.pkg.ssp", "Enc.pkg.ssp"]);
    let err = games::parse_file_fails("Game-double-edge-should-fail.comp.ssp", &pkgs);

    assert!(
        matches!(
            &err,
            ParseGameError::DuplicateEdgeDefinition(DuplicateEdgeDefinitionError {
                pkg_inst_name,
                oracle_name,
                ..
            }) if pkg_inst_name == "Enc" && oracle_name == "Get"
        ),
        "got instead:\n{err:?}",
        //err = err,
        err = miette::Report::new(err)
    );

    let report = miette::Report::new(err);
    println!("{report:?}");
}

#[test]
fn edge_connected_but_not_imported() {
    let pkgs = packages::parse_files(&["PRF.pkg.ssp", "KeyReal.pkg.ssp", "Enc.pkg.ssp"]);
    let err = games::parse_file_fails("Game-too-many-edges-left-should-fail.comp.ssp", &pkgs);

    assert!(
        matches!(
            &err,
            ParseGameError::UnusedEdge(UnusedEdgeError {
                pkg_inst_name,
                pkg_name,
                oracle_name,
                ..
            }) if pkg_inst_name == "Enc" && pkg_name == "Enc" && oracle_name == "Eval"
        ),
        "got instead:\n{err:?}",
        //err = err,
        err = miette::Report::new(err)
    );

    let report = miette::Report::new(err);
    println!("{report:?}");
}

#[test]
fn oracle_imported_but_not_exported() {
    let pkgs = packages::parse_files(&["PRF.pkg.ssp", "KeyReal.pkg.ssp", "Enc.pkg.ssp"]);
    let err = games::parse_file_fails("Game-too-many-edges-right-should-fail.comp.ssp", &pkgs);

    assert!(
        matches!(
            &err,
            ParseGameError::UndefinedOracle(UndefinedOracleError {
                source_code,
                at,
                oracle_name,
                inst_name,
            }) if oracle_name == "Enc" && inst_name == "key" && &source_code.inner()[at.offset()..(at.offset()+at.len())] == "Enc"
        ),
        "got instead:\n{err:?}",
        //err = err,
        err = miette::Report::new(err)
    );

    let report = miette::Report::new(err);
    println!("{report:?}");
}

#[test]
fn pkg_instance_name_clashes_with_const() {
    let pkgs = packages::parse_files(&["PRF.pkg.ssp"]);
    let code = r#"composition Clash {
    const n: Integer;
    const prf: fn Bits(n), Bits(n) -> Bits(n);

    instance prf = PRF {
        params {
            n:   n,
            prf: prf,
        }
    }

    compose {
        adversary: {
            Eval: prf,
        },
    }
}"#;
    let err = games::parse_fails(code, "clash.comp.ssp", &pkgs);

    assert!(
        matches!(
            &err,
            ParseGameError::IdentifierAlreadyDeclared(IdentifierAlreadyDeclaredError {
                source_code,
                at,
                ident_name,
            }) if ident_name == "prf"
                && &source_code.inner()[at.offset()..(at.offset()+at.len())] == "prf"
                && at.offset() == code.find("instance prf").unwrap() + "instance ".len()
        ),
        "got instead:\n{err:?}",
        err = miette::Report::new(err)
    );

    let report = miette::Report::new(err);
    println!("{report:?}");
}

#[test]
fn duplicate_const_decl() {
    let pkgs = packages::parse_files(&["PRF.pkg.ssp"]);
    let code = r#"composition Clash {
    const n: Integer;
    const n: Integer;

    compose {
    }
}"#;
    let err = games::parse_fails(code, "clash.comp.ssp", &pkgs);

    assert!(
        matches!(
            &err,
            ParseGameError::IdentifierAlreadyDeclared(IdentifierAlreadyDeclaredError {
                at,
                ident_name,
                ..
            }) if ident_name == "n" && at.offset() == code.rfind("const n").unwrap() + "const ".len()
        ),
        "got instead:\n{err:?}",
        err = miette::Report::new(err)
    );

    let report = miette::Report::new(err);
    println!("{report:?}");
}

#[test]
fn arithmetic_on_a_type_parameter_in_a_composition_is_rejected_with_its_declaration() {
    let pkg_code = "package P {\n    params {\n        n: Integer\n    }\n\n    oracle Get() -> Bool {\n        return true;\n    }\n}\n";
    let (name, pkg) = packages::parse(pkg_code, "P.pkg.ssp");
    let pkg_map = HashMap::from_iter(vec![(name, pkg)]);
    let game_code = "composition G {\n    types {\n        T\n    }\n\n    const z: T;\n\n    instance P = P {\n        params {\n            n: (z + z),\n        }\n    }\n\n    compose {\n        adversary: {\n            Get: P,\n        },\n    }\n}\n";

    let err = games::parse_fails(game_code, "G.comp.ssp", &pkg_map);

    let ParseGameError::ParseExpression(ParseExpressionError::TypeParameterOperation(err)) = &err
    else {
        panic!("expected a type parameter operation error, got {err:?}");
    };
    assert_eq!((err.operation, err.type_param.as_str()), ("+", "T"));
    let declared_at = err.declared_at.expect("the declaration of T has a label");
    assert_eq!(slice_source_span(&err.source_code, &declared_at), "T");
}
