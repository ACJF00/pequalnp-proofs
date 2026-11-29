import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81000_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [13, 2]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [23, 5]⟩, ⟨.and, [24, 10]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_81000_aux

theorem PEqualNP.Outside.L_meta_81000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27998782095 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81000_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81000_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
