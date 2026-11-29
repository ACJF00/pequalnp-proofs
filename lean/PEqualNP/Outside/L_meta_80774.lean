import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80774_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [22, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 26]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [28, 10]⟩, ⟨.and, [12, 29]⟩, ⟨.or, [16, 21]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 27]⟩, ⟨.or, [33, 30]⟩], 34⟩

end PEqualNP.Outside.L_meta_80774_aux

theorem PEqualNP.Outside.L_meta_80774 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59886034630 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80774_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80774_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
