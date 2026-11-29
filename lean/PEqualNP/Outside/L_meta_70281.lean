import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70281_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [4, 16]⟩, ⟨.not, [18]⟩, ⟨.and, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70281_aux

theorem PEqualNP.Outside.L_meta_70281 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950755 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70281_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70281_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
