import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74531_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 9]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 13]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [20, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74531_aux

theorem PEqualNP.Outside.L_meta_74531 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33143971 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74531_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74531_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
