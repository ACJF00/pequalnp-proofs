import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80952_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 2]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [22, 4]⟩, ⟨.and, [23, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80952_aux

theorem PEqualNP.Outside.L_meta_80952 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10661940212 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80952_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80952_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
