import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133938_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 9]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_133938_aux

theorem PEqualNP.Outside.L_meta_133938 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495845 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133938_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133938_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
