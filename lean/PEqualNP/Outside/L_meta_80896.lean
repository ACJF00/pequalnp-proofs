import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80896_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [20, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [2, 22]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [24, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [3, 26]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_80896_aux

theorem PEqualNP.Outside.L_meta_80896 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61770888737 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80896_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80896_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
