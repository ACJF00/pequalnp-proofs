import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116366_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_116366_aux

theorem PEqualNP.Outside.L_meta_116366 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17318383 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116366_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116366_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
