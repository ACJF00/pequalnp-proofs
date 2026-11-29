import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80568_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [18, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [22, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [17, 21]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_80568_aux

theorem PEqualNP.Outside.L_meta_80568 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67752555168 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80568_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80568_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
