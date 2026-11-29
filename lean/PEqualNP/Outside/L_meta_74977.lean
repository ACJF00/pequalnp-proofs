import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74977_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [13, 14]⟩], 15⟩

end PEqualNP.Outside.L_meta_74977_aux

theorem PEqualNP.Outside.L_meta_74977 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32607329 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74977_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74977_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
