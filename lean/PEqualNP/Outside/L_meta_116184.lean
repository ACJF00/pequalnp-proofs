import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116184_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [16, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_116184_aux

theorem PEqualNP.Outside.L_meta_116184 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17144994 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116184_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116184_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
