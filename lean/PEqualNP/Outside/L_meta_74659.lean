import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74659_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74659_aux

theorem PEqualNP.Outside.L_meta_74659 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33533159 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74659_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74659_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
