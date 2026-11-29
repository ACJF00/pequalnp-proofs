import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74631_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [16, 18]⟩, ⟨.and, [3, 19]⟩, ⟨.or, [6, 18]⟩, ⟨.or, [14, 17]⟩, ⟨.and, [11, 21]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_74631_aux

theorem PEqualNP.Outside.L_meta_74631 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33347183 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74631_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74631_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
