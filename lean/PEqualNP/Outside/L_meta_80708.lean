import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80708_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [23, 9]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [21, 10]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [28, 18]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 24]⟩, ⟨.or, [32, 27]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_80708_aux

theorem PEqualNP.Outside.L_meta_80708 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42393107881 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80708_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80708_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
