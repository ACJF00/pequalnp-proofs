import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73805_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [17]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [12, 20]⟩, ⟨.or, [16, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_73805_aux

theorem PEqualNP.Outside.L_meta_73805 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922543 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73805_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73805_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
