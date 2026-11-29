import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81086_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [25, 10]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [24, 27]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 28]⟩], 31⟩

end PEqualNP.Outside.L_meta_81086_aux

theorem PEqualNP.Outside.L_meta_81086 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32384609661 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81086_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81086_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
