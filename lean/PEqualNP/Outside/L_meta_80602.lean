import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80602_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [19, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [3, 21]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [4, 24]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [27, 18]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80602_aux

theorem PEqualNP.Outside.L_meta_80602 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30667721076 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80602_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80602_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
