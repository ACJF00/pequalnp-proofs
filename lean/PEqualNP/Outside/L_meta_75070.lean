import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75070_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [17, 19]⟩, ⟨.and, [6, 9]⟩, ⟨.not, [20]⟩, ⟨.or, [4, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_75070_aux

theorem PEqualNP.Outside.L_meta_75070 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32943331 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75070_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75070_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
