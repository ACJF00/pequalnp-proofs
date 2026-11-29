import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81178_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [24, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [26, 8]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_81178_aux

theorem PEqualNP.Outside.L_meta_81178 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8555115068 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81178_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81178_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
