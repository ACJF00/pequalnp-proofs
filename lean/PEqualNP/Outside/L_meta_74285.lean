import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74285_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [7, 15]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [8, 20]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [17, 23]⟩, ⟨.or, [19, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_74285_aux

theorem PEqualNP.Outside.L_meta_74285 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29085165 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74285_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74285_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
