import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_71140_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 21]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [12, 24]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [4, 26]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_71140_aux

theorem PEqualNP.Outside.L_meta_71140 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22772022294 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71140_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_71140_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
