import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74895_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [11, 17]⟩, ⟨.not, [18]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [19, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74895_aux

theorem PEqualNP.Outside.L_meta_74895 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080871 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74895_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74895_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
