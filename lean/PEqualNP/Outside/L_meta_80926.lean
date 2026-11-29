import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80926_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [22, 8]⟩, ⟨.and, [21, 23]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [26, 24]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_80926_aux

theorem PEqualNP.Outside.L_meta_80926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53538182252 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80926_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80926_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
