import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80838_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [22, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [26, 4]⟩, ⟨.and, [27, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [29, 30]⟩, ⟨.or, [16, 21]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 28]⟩, ⟨.or, [34, 31]⟩], 35⟩

end PEqualNP.Outside.L_meta_80838_aux

theorem PEqualNP.Outside.L_meta_80838 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59692987643 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80838_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80838_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
