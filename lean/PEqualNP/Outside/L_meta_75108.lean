import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75108_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [8, 11]⟩, ⟨.not, [0]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [4]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [12, 18]⟩, ⟨.not, [19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75108_aux

theorem PEqualNP.Outside.L_meta_75108 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33008871 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75108_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75108_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
