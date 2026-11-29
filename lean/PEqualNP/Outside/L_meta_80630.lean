import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80630_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [20, 9]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80630_aux

theorem PEqualNP.Outside.L_meta_80630 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13429085176 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80630_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80630_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
