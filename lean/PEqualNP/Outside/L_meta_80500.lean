import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80500_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [17, 9]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [20, 10]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [4, 24]⟩, ⟨.and, [5, 20]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_80500_aux

theorem PEqualNP.Outside.L_meta_80500 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10114884778 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80500_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80500_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
