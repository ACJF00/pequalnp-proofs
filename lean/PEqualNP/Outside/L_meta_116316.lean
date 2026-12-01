import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116316_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [18, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_116316_aux

theorem PEqualNP.Outside.L_meta_116316 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312999 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116316_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116316_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
