import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75222_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 9]⟩, ⟨.not, [15]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [3, 16]⟩, ⟨.and, [18, 19]⟩, ⟨.not, [20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75222_aux

theorem PEqualNP.Outside.L_meta_75222 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144237 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75222_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75222_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
