import Lake
open Lake DSL

require RwLog from "../../lean"
require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @ "5a392f4b80a4d0d05abc240eb2a7fa70622a9a35" / "backends/lean"

package RwLogVerified where
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
  extraDepTargets := #[`prepareAeneas]

/-- Give Aeneas's generated discriminant instances qualified names before
Lean loads any independently extracted kernel. -/
target prepareAeneas : Unit := do
  let some backend ← findPackageByName? `aeneas | error "missing Aeneas workspace dependency"
  let path := backend.dir / "Aeneas" / "Data" / "Discriminant.lean"
  let source ← IO.FS.readFile path
  let before := "  let instStx ← `(@[expose] public instance $binders:bracketedBinder* :"
  let after := "  let instName := mkIdent (`_root_ ++ Name.mkStr declName \"instDiscriminant\")\n" ++
    "  let instStx ← `(@[expose] public instance $instName:ident $binders:bracketedBinder* :"
  if (source.splitOn after).length == 2 && (source.splitOn before).length == 1 then
    return .nil
  let [leading, trailing] := source.splitOn before | error "Aeneas discriminant source differs from the pinned backend"
  let temporary := path.withExtension s!"lean.{← IO.Process.getPID}.rwlog"
  IO.FS.writeFile temporary (leading ++ after ++ trailing)
  IO.FS.rename temporary path
  return .nil

lean_lib RwlogTerm where
  globs := #[.submodules `RwlogTerm]

lean_lib RwlogStd where
  globs := #[.submodules `RwlogStd]

lean_lib RwlogGraph where
  globs := #[.submodules `RwlogGraph]

lean_lib RwlogNativeGraph where
  globs := #[.submodules `RwlogNativeGraph]

lean_lib RwlogValidation where
  globs := #[.submodules `RwlogValidation]

lean_lib RwlogValidationSource where
  globs := #[.submodules `RwlogValidationSource]

lean_lib RwlogEngine where
  globs := #[.submodules `RwlogEngine]

lean_lib RwlogAnswers where
  globs := #[.submodules `RwlogAnswers]

lean_lib RwlogNativeAnswers where
  globs := #[.submodules `RwlogNativeAnswers]

lean_lib RwLogAnswers where
  srcDir := "../runtime/answers/lean"
  globs := #[.submodules `RwLogAnswers]

lean_lib RwlogAgenda where
  globs := #[.submodules `RwlogAgenda]

lean_lib RwlogSorts where
  globs := #[.submodules `RwlogSorts]

@[default_target]
lean_lib RwLogVerified where
  allowNonModules := true

@[default_target]
lean_lib RuntimeAudit
