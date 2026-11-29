import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76383_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [21, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [26, 20]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_76383_aux

theorem PEqualNP.Outside.L_meta_76383 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17753865830 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76383_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76383_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
