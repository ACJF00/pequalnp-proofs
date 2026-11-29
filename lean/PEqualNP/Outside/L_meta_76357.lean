import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76357_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [17, 8]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [22, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_76357_aux

theorem PEqualNP.Outside.L_meta_76357 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47799014691 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76357_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76357_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
