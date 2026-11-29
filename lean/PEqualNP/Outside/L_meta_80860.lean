import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80860_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [18, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [20, 8]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [22, 4]⟩, ⟨.and, [23, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [25, 4]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80860_aux

theorem PEqualNP.Outside.L_meta_80860 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10668567954 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80860_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80860_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
