import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69680_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [20, 4]⟩, ⟨.and, [21, 10]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [25, 17]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩], 29⟩

end PEqualNP.Outside.L_meta_69680_aux

theorem PEqualNP.Outside.L_meta_69680 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5143520265 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69680_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69680_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
