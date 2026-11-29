import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69634_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [5, 21]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_69634_aux

theorem PEqualNP.Outside.L_meta_69634 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53917279082 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69634_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69634_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
