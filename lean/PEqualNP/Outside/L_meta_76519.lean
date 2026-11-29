import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76519_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [20, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [27, 10]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [29, 8]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 28]⟩, ⟨.or, [34, 30]⟩], 35⟩

end PEqualNP.Outside.L_meta_76519_aux

theorem PEqualNP.Outside.L_meta_76519 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44755283036 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76519_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76519_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
