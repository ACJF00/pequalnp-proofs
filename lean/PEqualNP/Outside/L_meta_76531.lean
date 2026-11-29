import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76531_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_76531_aux

theorem PEqualNP.Outside.L_meta_76531 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27025761907 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76531_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76531_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
