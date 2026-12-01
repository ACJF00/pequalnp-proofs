import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116180_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [9]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [12, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116180_aux

theorem PEqualNP.Outside.L_meta_116180 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144931 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116180_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116180_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
