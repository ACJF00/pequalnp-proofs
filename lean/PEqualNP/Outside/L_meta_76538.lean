import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76538_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [24, 26]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_76538_aux

theorem PEqualNP.Outside.L_meta_76538 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22814352070 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76538_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76538_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
