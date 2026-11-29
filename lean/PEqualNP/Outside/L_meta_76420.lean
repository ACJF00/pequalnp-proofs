import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76420_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 9]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [21, 10]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [5, 26]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_76420_aux

theorem PEqualNP.Outside.L_meta_76420 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5577210073 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76420_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76420_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
