import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80392_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [8, 19]⟩, ⟨.or, [1, 20]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [18, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_80392_aux

theorem PEqualNP.Outside.L_meta_80392 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11358130165 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80392_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80392_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
