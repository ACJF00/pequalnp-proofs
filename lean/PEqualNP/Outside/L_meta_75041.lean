import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75041_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 7]⟩, ⟨.not, [0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_75041_aux

theorem PEqualNP.Outside.L_meta_75041 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32810279 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75041_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75041_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
