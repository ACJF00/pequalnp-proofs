import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74297_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [22, 9]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [25, 18]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_74297_aux

theorem PEqualNP.Outside.L_meta_74297 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 30238447 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74297_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74297_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
