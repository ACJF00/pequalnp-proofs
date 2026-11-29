import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74481_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 9]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [0, 16]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [4, 18]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [15, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74481_aux

theorem PEqualNP.Outside.L_meta_74481 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33074405 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74481_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74481_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
