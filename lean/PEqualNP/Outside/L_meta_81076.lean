import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81076_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 10]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [8, 21]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [18, 20]⟩, ⟨.and, [19, 22]⟩, ⟨.or, [24, 25]⟩, ⟨.and, [17, 23]⟩, ⟨.or, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_81076_aux

theorem PEqualNP.Outside.L_meta_81076 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48751446130 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81076_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81076_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
