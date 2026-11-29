import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80456_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [21, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [25, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [26, 27]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [29, 30]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [32, 24]⟩, ⟨.or, [33, 28]⟩, ⟨.or, [34, 31]⟩], 35⟩

end PEqualNP.Outside.L_meta_80456_aux

theorem PEqualNP.Outside.L_meta_80456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40230549415 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80456_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80456_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
