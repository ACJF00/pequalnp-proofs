import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80302_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [22, 10]⟩, ⟨.and, [4, 23]⟩, ⟨.and, [5, 22]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [26, 18]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_80302_aux

theorem PEqualNP.Outside.L_meta_80302 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3552076457 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80302_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80302_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
