import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133934_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [18, 19]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_133934_aux

theorem PEqualNP.Outside.L_meta_133934 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494797 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133934_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133934_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
