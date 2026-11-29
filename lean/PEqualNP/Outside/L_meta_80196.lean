import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80196_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [17, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [14, 3]⟩, ⟨.or, [24, 4]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [28, 18]⟩, ⟨.or, [29, 20]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_80196_aux

theorem PEqualNP.Outside.L_meta_80196 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66047719870 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80196_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80196_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
