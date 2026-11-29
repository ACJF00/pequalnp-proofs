import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80272_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [18, 10]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [22, 10]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [25, 9]⟩, ⟨.or, [26, 10]⟩, ⟨.and, [4, 27]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [29, 10]⟩, ⟨.and, [5, 30]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [32, 21]⟩, ⟨.or, [33, 24]⟩, ⟨.or, [34, 28]⟩, ⟨.or, [35, 31]⟩], 36⟩

end PEqualNP.Outside.L_meta_80272_aux

theorem PEqualNP.Outside.L_meta_80272 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29500087235 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80272_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80272_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
