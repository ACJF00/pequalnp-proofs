import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73441_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 17]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_73441_aux

theorem PEqualNP.Outside.L_meta_73441 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690026 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73441_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73441_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
