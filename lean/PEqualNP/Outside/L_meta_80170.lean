import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80170_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 8]⟩, ⟨.and, [14, 9]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [25, 11]⟩, ⟨.or, [13, 18]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80170_aux

theorem PEqualNP.Outside.L_meta_80170 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42271319710 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80170_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80170_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
