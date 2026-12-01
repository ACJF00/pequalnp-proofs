import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120182_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.not, [16]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [17, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120182_aux

theorem PEqualNP.Outside.L_meta_120182 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20361601 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120182_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120182_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
