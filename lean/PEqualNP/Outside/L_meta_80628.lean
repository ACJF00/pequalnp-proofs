import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80628_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [20, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [24, 26]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [28, 4]⟩, ⟨.and, [29, 7]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 27]⟩, ⟨.or, [33, 30]⟩], 34⟩

end PEqualNP.Outside.L_meta_80628_aux

theorem PEqualNP.Outside.L_meta_80628 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48182650728 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80628_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80628_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
