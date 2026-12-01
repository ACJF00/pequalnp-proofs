import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116002_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_116002_aux

theorem PEqualNP.Outside.L_meta_116002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231651 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116002_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116002_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
