import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81104_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [18, 20]⟩, ⟨.and, [14, 17]⟩, ⟨.or, [16, 22]⟩, ⟨.and, [9, 19]⟩, ⟨.or, [9, 20]⟩, ⟨.or, [18, 24]⟩, ⟨.or, [0, 25]⟩, ⟨.or, [8, 21]⟩, ⟨.and, [23, 28]⟩, ⟨.and, [26, 27]⟩, ⟨.or, [29, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_81104_aux

theorem PEqualNP.Outside.L_meta_81104 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49928425813 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81104_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81104_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
