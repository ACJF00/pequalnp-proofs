import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80956_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [2, 16]⟩, ⟨.or, [10, 19]⟩, ⟨.or, [8, 18]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [0, 17]⟩, ⟨.and, [22, 23]⟩, ⟨.and, [14, 21]⟩, ⟨.or, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_80956_aux

theorem PEqualNP.Outside.L_meta_80956 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66045079609 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80956_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80956_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
