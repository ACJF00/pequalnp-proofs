import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76217_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 10]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [10, 18]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [19, 21]⟩, ⟨.and, [20, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_76217_aux

theorem PEqualNP.Outside.L_meta_76217 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40605648402 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76217_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76217_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
