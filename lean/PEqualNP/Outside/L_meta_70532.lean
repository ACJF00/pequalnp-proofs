import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_70532_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [5, 13]⟩, ⟨.not, [9]⟩, ⟨.and, [14, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_70532_aux

theorem PEqualNP.Outside.L_meta_70532 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16227361 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70532_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_70532_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
