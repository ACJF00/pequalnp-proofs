import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74957_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 9]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [16]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 17]⟩, ⟨.or, [16, 21]⟩, ⟨.not, [22]⟩, ⟨.or, [5, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74957_aux

theorem PEqualNP.Outside.L_meta_74957 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 31317473 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74957_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74957_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
