import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80444_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [18, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_80444_aux

theorem PEqualNP.Outside.L_meta_80444 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35814366062 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80444_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80444_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
