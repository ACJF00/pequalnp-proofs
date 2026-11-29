import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80178_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [5, 27]⟩, ⟨.or, [14, 19]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_80178_aux

theorem PEqualNP.Outside.L_meta_80178 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54014086105 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80178_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80178_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
