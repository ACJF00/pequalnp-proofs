import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80312_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 6]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [8, 18]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [19, 22]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [21, 25]⟩, ⟨.or, [24, 26]⟩], 27⟩

end PEqualNP.Outside.L_meta_80312_aux

theorem PEqualNP.Outside.L_meta_80312 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60089065446 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80312_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80312_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
