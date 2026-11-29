import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74269_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_74269_aux

theorem PEqualNP.Outside.L_meta_74269 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29081059 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74269_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74269_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
