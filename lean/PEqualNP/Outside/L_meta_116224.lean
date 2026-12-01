import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116224_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [17, 8]⟩, ⟨.and, [3, 18]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [21, 16]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_116224_aux

theorem PEqualNP.Outside.L_meta_116224 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17214694 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116224_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116224_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
