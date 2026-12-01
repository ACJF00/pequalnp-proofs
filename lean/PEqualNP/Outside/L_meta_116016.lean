import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116016_aux

def circ : Circuit :=
  ⟨[⟨.not, [1]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116016_aux

theorem PEqualNP.Outside.L_meta_116016 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235585 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116016_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116016_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
