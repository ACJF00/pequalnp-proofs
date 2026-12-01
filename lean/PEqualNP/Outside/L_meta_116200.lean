import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116200_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_116200_aux

theorem PEqualNP.Outside.L_meta_116200 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17145061 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116200_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116200_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
