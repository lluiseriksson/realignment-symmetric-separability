import Lake
open Lake DSL

package «realignment_separability» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «RealignmentSeparability» where
  roots := #[`RealignmentSeparability]

lean_lib «AuditAxioms» where
  roots := #[`AuditAxioms]
