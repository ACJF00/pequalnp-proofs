import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81184_aux

def circ : Circuit :=
  ⟨[⟨.or, [8, 10]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [3, 18]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [20, 10]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [5, 24]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [26, 16]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_81184_aux

theorem PEqualNP.Outside.L_meta_81184 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59028080724 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81184_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81184_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
