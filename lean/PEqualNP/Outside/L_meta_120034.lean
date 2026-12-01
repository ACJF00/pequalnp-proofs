import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120034_aux

def circ : Circuit :=
  ⟨[⟨.not, [9]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120034_aux

theorem PEqualNP.Outside.L_meta_120034 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18320481 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120034_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120034_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
