import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80526_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [19, 9]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [5, 21]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [2, 24]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 25]⟩], 29⟩

end PEqualNP.Outside.L_meta_80526_aux

theorem PEqualNP.Outside.L_meta_80526 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29766043778 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80526_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80526_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
