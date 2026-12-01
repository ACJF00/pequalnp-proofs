import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_120036_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.not, [4]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120036_aux

theorem PEqualNP.Outside.L_meta_120036 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18320483 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_120036_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_120036_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
