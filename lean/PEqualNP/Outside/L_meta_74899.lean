import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74899_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 9]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 20]⟩, ⟨.not, [21]⟩, ⟨.or, [5, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74899_aux

theorem PEqualNP.Outside.L_meta_74899 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080993 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74899_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74899_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
