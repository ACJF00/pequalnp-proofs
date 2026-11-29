import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80420_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [23, 5]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [26, 3]⟩, ⟨.or, [27, 4]⟩, ⟨.or, [28, 5]⟩, ⟨.and, [29, 11]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [31, 20]⟩, ⟨.or, [32, 22]⟩, ⟨.or, [33, 25]⟩, ⟨.or, [34, 30]⟩], 35⟩

end PEqualNP.Outside.L_meta_80420_aux

theorem PEqualNP.Outside.L_meta_80420 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64266526562 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80420_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80420_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
