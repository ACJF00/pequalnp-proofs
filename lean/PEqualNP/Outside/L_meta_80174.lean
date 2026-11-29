import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80174_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [26, 6]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80174_aux

theorem PEqualNP.Outside.L_meta_80174 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41969071740 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80174_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80174_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
