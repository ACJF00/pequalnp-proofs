import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81042_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [2, 17]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [3, 19]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [20, 21]⟩, ⟨.and, [22, 23]⟩, ⟨.and, [18, 24]⟩, ⟨.or, [25, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_81042_aux

theorem PEqualNP.Outside.L_meta_81042 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 37565391591 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81042_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81042_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
