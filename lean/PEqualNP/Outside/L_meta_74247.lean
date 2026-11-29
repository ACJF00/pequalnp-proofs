import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74247_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [5, 17]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [14, 19]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [12, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74247_aux

theorem PEqualNP.Outside.L_meta_74247 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080871 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74247_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74247_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
