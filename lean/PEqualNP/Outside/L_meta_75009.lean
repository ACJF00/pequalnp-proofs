import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75009_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [9, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [5, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_75009_aux

theorem PEqualNP.Outside.L_meta_75009 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742625 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75009_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75009_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
