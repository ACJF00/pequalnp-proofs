import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75021_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 6]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_75021_aux

theorem PEqualNP.Outside.L_meta_75021 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808033 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75021_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75021_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
