import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69674_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [18, 10]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [2, 20]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_69674_aux

theorem PEqualNP.Outside.L_meta_69674 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5471970886 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69674_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69674_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
