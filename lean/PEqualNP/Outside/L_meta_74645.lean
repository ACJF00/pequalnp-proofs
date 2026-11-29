import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74645_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [13, 16]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [19, 21]⟩, ⟨.or, [17, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74645_aux

theorem PEqualNP.Outside.L_meta_74645 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33414639 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74645_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74645_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
