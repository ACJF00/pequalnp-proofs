import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74171_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [2, 18]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [5, 22]⟩, ⟨.or, [20, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74171_aux

theorem PEqualNP.Outside.L_meta_74171 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988011 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74171_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74171_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
