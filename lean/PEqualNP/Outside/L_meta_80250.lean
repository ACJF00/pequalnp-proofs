import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80250_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [16, 2]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [19, 7]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [21, 8]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [23, 4]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [26, 3]⟩, ⟨.or, [27, 4]⟩, ⟨.or, [28, 5]⟩, ⟨.and, [29, 11]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [31, 22]⟩, ⟨.or, [32, 25]⟩, ⟨.or, [33, 30]⟩], 34⟩

end PEqualNP.Outside.L_meta_80250_aux

theorem PEqualNP.Outside.L_meta_80250 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42727849367 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80250_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80250_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
