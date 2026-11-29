import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80908_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [21, 3]⟩, ⟨.or, [22, 5]⟩, ⟨.and, [23, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [25, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [27, 18]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80908_aux

theorem PEqualNP.Outside.L_meta_80908 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27412203343 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80908_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80908_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
