import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116380_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [2, 11]⟩, ⟨.not, [18]⟩, ⟨.or, [13, 19]⟩, ⟨.or, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_116380_aux

theorem PEqualNP.Outside.L_meta_116380 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18126945 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116380_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116380_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
