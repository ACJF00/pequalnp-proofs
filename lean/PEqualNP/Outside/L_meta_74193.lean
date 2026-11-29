import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74193_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [1, 16]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74193_aux

theorem PEqualNP.Outside.L_meta_74193 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 27057641 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74193_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74193_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
