import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81211_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [20, 4]⟩, ⟨.and, [21, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [24, 17]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_81211_aux

theorem PEqualNP.Outside.L_meta_81211 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2016188240 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81211_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81211_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
