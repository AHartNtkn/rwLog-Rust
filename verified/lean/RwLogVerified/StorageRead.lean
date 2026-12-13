import Aeneas

namespace RwLogVerified.StorageRead

open Aeneas Aeneas.Std Result

theorem read_slice {α : Type} (values : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values i = .ok values.val[i.val]? := rfl

theorem read_vec {α : Type} (values : alloc.vec.Vec α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values.deref i = .ok values.val[i.val]? := by
  rw [read_slice]
  simp only [alloc.vec.Vec.deref, Slice.from_val]

theorem row_read {α : Type} {values : Slice α} {i : Usize} {row : α}
    (returned : Slice.index_usize values i = .ok row) : values.val[i.val]? = some row := by
  unfold Slice.index_usize at returned
  split at returned
  · simp_all
  · simp_all

end RwLogVerified.StorageRead
