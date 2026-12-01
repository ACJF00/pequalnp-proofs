import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116004_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [10, 13]⟩, ⟨.or, [19, 15]⟩, ⟨.or, [20, 18]⟩], 21⟩

end PEqualNP.Outside.L_meta_116004_aux

theorem PEqualNP.Outside.L_meta_116004 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231652 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116004_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116004_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
