import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76398_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [20, 10]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [0, 22]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [27, 23]⟩, ⟨.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_76398_aux

theorem PEqualNP.Outside.L_meta_76398 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29170211958 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76398_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76398_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
