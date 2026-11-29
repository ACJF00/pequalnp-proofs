import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80580_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [14, 20]⟩, ⟨.and, [18, 21]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [22, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_80580_aux

theorem PEqualNP.Outside.L_meta_80580 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30538994197 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80580_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80580_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
