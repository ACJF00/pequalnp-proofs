import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80982_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [22, 13]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [24, 21]⟩, ⟨.or, [25, 23]⟩], 26⟩

end PEqualNP.Outside.L_meta_80982_aux

theorem PEqualNP.Outside.L_meta_80982 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19280968448 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80982_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80982_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
