import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76416_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [2, 19]⟩, ⟨.or, [12, 9]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [24, 9]⟩, ⟨.or, [27, 10]⟩, ⟨.and, [5, 28]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [30, 20]⟩, ⟨.or, [31, 23]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 29]⟩], 34⟩

end PEqualNP.Outside.L_meta_76416_aux

theorem PEqualNP.Outside.L_meta_76416 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29590283525 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76416_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76416_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
