import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80710_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [1, 19]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [22, 9]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [21, 24]⟩, ⟨.or, [22, 8]⟩, ⟨.or, [26, 9]⟩, ⟨.and, [3, 27]⟩, ⟨.or, [27, 10]⟩, ⟨.and, [5, 29]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 28]⟩, ⟨.or, [33, 30]⟩], 34⟩

end PEqualNP.Outside.L_meta_80710_aux

theorem PEqualNP.Outside.L_meta_80710 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34011527101 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80710_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80710_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
