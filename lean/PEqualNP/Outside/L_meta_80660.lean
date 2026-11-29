import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80660_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.or, [19, 10]⟩, ⟨.and, [1, 20]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [2, 22]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [24, 9]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [3, 26]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 27]⟩, ⟨.or, [32, 29]⟩], 33⟩

end PEqualNP.Outside.L_meta_80660_aux

theorem PEqualNP.Outside.L_meta_80660 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23600191358 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80660_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80660_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
