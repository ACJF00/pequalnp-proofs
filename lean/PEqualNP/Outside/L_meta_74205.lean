import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74205_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [18, 4]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [21, 3]⟩, ⟨.or, [22, 4]⟩, ⟨.and, [23, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [25, 17]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_74205_aux

theorem PEqualNP.Outside.L_meta_74205 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28105391 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74205_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74205_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
