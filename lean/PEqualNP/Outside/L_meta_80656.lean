import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80656_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 10]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [7, 17]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [11, 21]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [3, 20]⟩, ⟨.and, [22, 27]⟩, ⟨.and, [18, 25]⟩, ⟨.or, [26, 28]⟩, ⟨.or, [29, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_80656_aux

theorem PEqualNP.Outside.L_meta_80656 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24895186174 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80656_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80656_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
