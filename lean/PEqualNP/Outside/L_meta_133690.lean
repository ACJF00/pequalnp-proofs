import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133690_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [11, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_133690_aux

theorem PEqualNP.Outside.L_meta_133690 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 7 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561391 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133690_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133690_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
