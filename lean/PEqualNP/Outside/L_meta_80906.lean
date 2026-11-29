import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80906_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [18, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_80906_aux

theorem PEqualNP.Outside.L_meta_80906 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18689634688 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80906_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80906_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
