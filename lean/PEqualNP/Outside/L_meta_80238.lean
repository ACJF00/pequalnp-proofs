import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80238_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [1, 17]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [5, 25]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80238_aux

theorem PEqualNP.Outside.L_meta_80238 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65687020382 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80238_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80238_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
