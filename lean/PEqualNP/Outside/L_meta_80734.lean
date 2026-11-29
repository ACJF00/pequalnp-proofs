import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80734_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [20, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [21, 22]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [26, 10]⟩, ⟨.and, [25, 27]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 28]⟩], 32⟩

end PEqualNP.Outside.L_meta_80734_aux

theorem PEqualNP.Outside.L_meta_80734 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12854533975 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80734_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80734_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
