import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80698_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 11]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [9, 16]⟩, ⟨.and, [14, 20]⟩, ⟨.or, [2, 17]⟩, ⟨.or, [0, 22]⟩, ⟨.or, [7, 15]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [21, 23]⟩, ⟨.and, [19, 26]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [27, 28]⟩, ⟨.or, [13, 29]⟩], 30⟩

end PEqualNP.Outside.L_meta_80698_aux

theorem PEqualNP.Outside.L_meta_80698 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16154527338 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80698_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80698_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
