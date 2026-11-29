import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81166_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [19, 8]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [20, 9]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [5, 24]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [26, 18]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_81166_aux

theorem PEqualNP.Outside.L_meta_81166 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38908358145 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81166_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81166_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
