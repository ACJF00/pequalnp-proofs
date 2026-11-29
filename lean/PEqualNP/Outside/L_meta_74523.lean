import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74523_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [13, 19]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74523_aux

theorem PEqualNP.Outside.L_meta_74523 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142119 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74523_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74523_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
