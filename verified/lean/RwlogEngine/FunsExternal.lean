module
public import RwlogEngine.StdPorts

@[expose] public section

open Aeneas Aeneas.Std
noncomputable section

namespace rwlog_engine

/-- The two extraction units expose the same standard map dictionary. -/
def validation.mapDictionary {M K : Type _} (map : validation.ValidationMap M K) :
    rwlog.validation.ValidationMap M K :=
  ⟨map.empty, map.lookup, map.write, map.reserve_entry⟩

def validation.groundDictionary {G : Type _} (storage : validation.GroundStorage G) :
    rwlog.validation.GroundStorage G :=
  ⟨validation.mapDictionary storage.ValidationMapSelfUsizeInst,
    storage.pop_frame, storage.reserve_frames⟩

def validation.GroundStates.Insts.CoreDefaultDefault.default {G : Type _}
    (storage : validation.GroundStorage G) : Result (rwlog.validation.GroundStates G) :=
  rwlog.validation.GroundStates.Insts.CoreDefaultDefault.default (validation.groundDictionary storage)

namespace std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.RwlogValidationGroundStorage

abbrev reserve_frames :=
  @rwlog.std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.RwlogValidationGroundStorage.reserve_frames

abbrev pop_frame :=
  @rwlog.std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.RwlogValidationGroundStorage.pop_frame

end std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.RwlogValidationGroundStorage

namespace std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap

abbrev reserve_entry :=
  @rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap.reserve_entry

abbrev write :=
  @rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap.write

abbrev lookup :=
  @rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap.lookup

abbrev empty :=
  @rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap.empty

end std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap

abbrev validation.ConstraintError.Insts.CoreConvertFromGroupingError.from :=
  rwlog.validation.ConstraintError.Insts.CoreConvertFromGroupingError.from

def validation.PreparedSorts.membership_table {M : Type _}
    (map : validation.ValidationMap M U32) :
    rwlog.validation.PreparedSorts M → Result (Slice (alloc.vec.Vec Bool) × Usize) :=
  rwlog.validation.PreparedSorts.membership_table (validation.mapDictionary map)

def validation.PreparedSorts.start_constraint {M : Type _}
    (map : validation.ValidationMap M U32) :
    rwlog.validation.PreparedSorts M → Usize → Result rwlog.validation.ConstraintJob :=
  rwlog.validation.PreparedSorts.start_constraint (validation.mapDictionary map)

def validation.PreparedSorts.sort_column {M : Type _} (map : validation.ValidationMap M U32) :
    rwlog.validation.PreparedSorts M → Usize → Result (Option Usize) :=
  rwlog.validation.PreparedSorts.sort_column (validation.mapDictionary map)

end rwlog_engine
