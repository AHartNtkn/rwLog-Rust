import Lake
open Lake DSL

require RwLog from "../../lean"
require aeneas from git
  "https://github.com/AeneasVerif/aeneas" @ "5a392f4b80a4d0d05abc240eb2a7fa70622a9a35" / "backends/lean"

package RwLogVerified where
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

lean_lib RwlogCertificate where
  globs := #[.submodules `RwlogCertificate]

lean_lib RwlogDriver where
  globs := #[.submodules `RwlogDriver]

lean_lib RwlogFamily where
  globs := #[.submodules `RwlogFamily]

lean_lib RwlogRelational where
  globs := #[.submodules `RwlogRelational]

@[default_target]
lean_lib RwLogVerified where
  allowNonModules := true
