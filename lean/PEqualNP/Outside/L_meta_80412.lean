import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80412_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [18, 10]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_80412_aux

theorem PEqualNP.Outside.L_meta_80412 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 55415291803 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80412_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80412_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
