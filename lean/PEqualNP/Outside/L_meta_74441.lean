import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74441_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [2, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [12, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74441_aux

theorem PEqualNP.Outside.L_meta_74441 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33008867 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74441_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74441_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
