import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76481_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [2, 25]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_76481_aux

theorem PEqualNP.Outside.L_meta_76481 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36684278636 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76481_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76481_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
