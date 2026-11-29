import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76552_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [21, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 8]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [28, 7]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [30, 11]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [32, 24]⟩, ⟨.or, [33, 27]⟩, ⟨.or, [34, 29]⟩, ⟨.or, [35, 31]⟩], 36⟩

end PEqualNP.Outside.L_meta_76552_aux

theorem PEqualNP.Outside.L_meta_76552 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65931208634 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76552_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76552_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
