import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80870_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [3, 20]⟩, ⟨.and, [4, 8]⟩, ⟨.and, [5, 12]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_80870_aux

theorem PEqualNP.Outside.L_meta_80870 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6525897758 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80870_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80870_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
