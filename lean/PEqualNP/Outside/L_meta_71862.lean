import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_71862_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [10, 17]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_71862_aux

theorem PEqualNP.Outside.L_meta_71862 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530669 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71862_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_71862_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
