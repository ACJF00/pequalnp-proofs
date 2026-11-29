import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74513_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 9]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74513_aux

theorem PEqualNP.Outside.L_meta_74513 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33139943 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74513_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74513_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
