import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80606_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [14, 20]⟩, ⟨.or, [6, 19]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [7, 18]⟩, ⟨.or, [21, 24]⟩, ⟨.and, [17, 25]⟩, ⟨.or, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_80606_aux

theorem PEqualNP.Outside.L_meta_80606 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39745021945 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80606_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80606_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
