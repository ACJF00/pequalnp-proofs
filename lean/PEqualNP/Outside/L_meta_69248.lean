import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69248_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 10]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [12, 19]⟩, ⟨.or, [18, 20]⟩, ⟨.or, [14, 20]⟩, ⟨.or, [7, 17]⟩, ⟨.or, [11, 21]⟩, ⟨.or, [16, 25]⟩, ⟨.and, [22, 24]⟩, ⟨.and, [23, 26]⟩, ⟨.or, [27, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_69248_aux

theorem PEqualNP.Outside.L_meta_69248 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48820212744 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69248_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69248_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
