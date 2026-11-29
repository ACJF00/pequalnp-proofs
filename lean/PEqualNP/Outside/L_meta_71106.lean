import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_71106_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [8, 16]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [8, 19]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [17, 20]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [22, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_71106_aux

theorem PEqualNP.Outside.L_meta_71106 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17462526533 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_71106_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_71106_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
