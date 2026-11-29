import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70517_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_70517_aux

theorem PEqualNP.Outside.L_meta_70517 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16221217 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70517_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70517_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
