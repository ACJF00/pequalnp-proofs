import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81044_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 10]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_81044_aux

theorem PEqualNP.Outside.L_meta_81044 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31413898213 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81044_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81044_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
