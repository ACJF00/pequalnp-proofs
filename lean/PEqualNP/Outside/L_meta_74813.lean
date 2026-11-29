import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74813_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 12]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [2, 17]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [16, 19]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [20, 21]⟩, ⟨.not, [22]⟩, ⟨.or, [10, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74813_aux

theorem PEqualNP.Outside.L_meta_74813 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26988013 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74813_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74813_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
