import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80936_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [18, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [22, 6]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_80936_aux

theorem PEqualNP.Outside.L_meta_80936 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10121253938 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80936_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80936_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
