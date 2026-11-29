import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74517_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [1, 19]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [13, 18]⟩, ⟨.or, [21, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74517_aux

theorem PEqualNP.Outside.L_meta_74517 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33141987 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74517_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74517_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
