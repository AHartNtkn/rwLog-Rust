module
public import RwlogNativeAnswers.TypesExternal
public import RwlogNativeGraph.Funs
public import RwlogValidation.Types
public import RwlogValidationSource.Funs

@[expose] public section

open Aeneas Aeneas.Std

@[rust_type "std::collections::hash::map::OccupiedEntry" (mutRegions := #[0])]
abbrev std.collections.hash.map.OccupiedEntry (K : Type _) (V : Type _) (_A : Type _) := K × V

@[rust_type "std::collections::hash::map::VacantEntry" (mutRegions := #[0])]
abbrev std.collections.hash.map.VacantEntry (K : Type _) (V : Type _) (_A : Type _) := K × Option V

@[rust_type "alloc::collections::vec_deque::VecDeque"]
abbrev alloc.collections.vec_deque.VecDeque (T : Type _) (_A : Type _) := List T
