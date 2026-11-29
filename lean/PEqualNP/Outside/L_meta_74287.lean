import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74287_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [16, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74287_aux

theorem PEqualNP.Outside.L_meta_74287 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29085167 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74287_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74287_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
