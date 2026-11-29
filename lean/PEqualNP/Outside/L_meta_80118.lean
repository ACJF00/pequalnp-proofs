import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80118_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [16, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [20, 8]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [2, 23]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [26, 9]⟩, ⟨.or, [27, 10]⟩, ⟨.and, [25, 28]⟩, ⟨.or, [21, 10]⟩, ⟨.and, [5, 30]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [32, 24]⟩, ⟨.or, [33, 29]⟩, ⟨.or, [34, 31]⟩], 35⟩

end PEqualNP.Outside.L_meta_80118_aux

theorem PEqualNP.Outside.L_meta_80118 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25190399418 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80118_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80118_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
