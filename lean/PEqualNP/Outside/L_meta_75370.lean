import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75370_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [16, 17]⟩], 19⟩

end PEqualNP.Outside.L_meta_75370_aux

theorem PEqualNP.Outside.L_meta_75370 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33553895 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75370_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75370_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
