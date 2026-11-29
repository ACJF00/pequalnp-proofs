import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80348_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [21, 10]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [24, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [26, 6]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_80348_aux

theorem PEqualNP.Outside.L_meta_80348 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 32642353093 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80348_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80348_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
