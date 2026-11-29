import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75342_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 9]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.not, [14]⟩], 17⟩

end PEqualNP.Outside.L_meta_75342_aux

theorem PEqualNP.Outside.L_meta_75342 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33537255 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75342_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75342_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
