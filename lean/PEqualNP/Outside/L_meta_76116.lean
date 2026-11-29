import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76116_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [18, 11]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [24, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [12, 26]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 27]⟩], 31⟩

end PEqualNP.Outside.L_meta_76116_aux

theorem PEqualNP.Outside.L_meta_76116 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53569082881 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76116_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76116_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
