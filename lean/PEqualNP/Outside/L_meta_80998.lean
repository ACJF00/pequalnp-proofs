import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80998_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 11]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 21]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80998_aux

theorem PEqualNP.Outside.L_meta_80998 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47853977498 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80998_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80998_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
