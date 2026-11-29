import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76418_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [21, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [28, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [29, 30]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [32, 24]⟩, ⟨.or, [33, 27]⟩, ⟨.or, [34, 31]⟩], 35⟩

end PEqualNP.Outside.L_meta_76418_aux

theorem PEqualNP.Outside.L_meta_76418 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 27 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67040159181 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76418_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76418_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
