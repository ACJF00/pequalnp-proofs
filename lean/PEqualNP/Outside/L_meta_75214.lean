import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75214_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [10, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75214_aux

theorem PEqualNP.Outside.L_meta_75214 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144167 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75214_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75214_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
