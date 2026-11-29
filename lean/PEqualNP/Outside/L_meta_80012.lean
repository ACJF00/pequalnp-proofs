import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80012_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 11]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [1, 18]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [9, 22]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [4, 23]⟩, ⟨.and, [19, 25]⟩, ⟨.or, [6, 24]⟩, ⟨.or, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_80012_aux

theorem PEqualNP.Outside.L_meta_80012 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47041606721 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80012_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80012_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
