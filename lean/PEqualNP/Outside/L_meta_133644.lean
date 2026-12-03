import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133644_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [11, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [5, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_133644_aux

theorem PEqualNP.Outside.L_meta_133644 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18322531 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133644_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133644_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
