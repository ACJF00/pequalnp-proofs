import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81098_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [18, 2]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [24, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [26, 17]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_81098_aux

theorem PEqualNP.Outside.L_meta_81098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45459099400 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81098_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81098_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
