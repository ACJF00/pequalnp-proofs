import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80738_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [19, 8]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [22, 3]⟩, ⟨.and, [23, 10]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80738_aux

theorem PEqualNP.Outside.L_meta_80738 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39887280882 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80738_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80738_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
