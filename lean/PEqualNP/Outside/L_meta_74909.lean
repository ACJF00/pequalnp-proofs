import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74909_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [19, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [16, 21]⟩, ⟨.not, [23]⟩, ⟨.or, [18, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_74909_aux

theorem PEqualNP.Outside.L_meta_74909 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080999 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74909_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74909_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
