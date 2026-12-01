import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120078_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩, ⟨.and, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120078_aux

theorem PEqualNP.Outside.L_meta_120078 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18366958 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120078_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120078_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
