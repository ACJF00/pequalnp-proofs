import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80326_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [20, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [22, 11]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 23]⟩], 27⟩

end PEqualNP.Outside.L_meta_80326_aux

theorem PEqualNP.Outside.L_meta_80326 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4839969726 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80326_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80326_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
