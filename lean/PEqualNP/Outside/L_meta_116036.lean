import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116036_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 7]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [0]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [13, 16]⟩, ⟨.not, [17]⟩, ⟨.and, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_116036_aux

theorem PEqualNP.Outside.L_meta_116036 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235814 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116036_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116036_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
