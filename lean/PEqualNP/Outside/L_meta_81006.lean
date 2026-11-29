import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81006_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [12, 17]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 19]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [4, 21]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [11, 23]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [4, 20]⟩, ⟨.or, [1, 26]⟩, ⟨.or, [24, 27]⟩, ⟨.and, [22, 25]⟩, ⟨.and, [29, 30]⟩, ⟨.or, [28, 31]⟩], 32⟩

end PEqualNP.Outside.L_meta_81006_aux

theorem PEqualNP.Outside.L_meta_81006 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24257069046 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81006_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81006_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
