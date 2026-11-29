import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80560_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 21]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [2, 23]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [25, 18]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_80560_aux

theorem PEqualNP.Outside.L_meta_80560 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33785695380 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80560_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80560_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
