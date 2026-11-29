import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74437_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [16, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74437_aux

theorem PEqualNP.Outside.L_meta_74437 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006887 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74437_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74437_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
