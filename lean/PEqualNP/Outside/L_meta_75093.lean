import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75093_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [20, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_75093_aux

theorem PEqualNP.Outside.L_meta_75093 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006755 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75093_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75093_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
