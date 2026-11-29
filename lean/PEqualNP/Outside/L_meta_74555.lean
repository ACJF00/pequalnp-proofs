import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74555_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74555_aux

theorem PEqualNP.Outside.L_meta_74555 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144293 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74555_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74555_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
