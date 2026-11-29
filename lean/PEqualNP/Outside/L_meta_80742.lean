import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80742_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [21, 8]⟩, ⟨.or, [22, 9]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [5, 24]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_80742_aux

theorem PEqualNP.Outside.L_meta_80742 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33299202618 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80742_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80742_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
