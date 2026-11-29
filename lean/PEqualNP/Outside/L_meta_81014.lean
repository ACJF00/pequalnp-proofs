import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81014_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [19, 10]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [23, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [0, 25]⟩, ⟨.or, [17, 22]⟩, ⟨.or, [27, 24]⟩, ⟨.or, [28, 26]⟩], 29⟩

end PEqualNP.Outside.L_meta_81014_aux

theorem PEqualNP.Outside.L_meta_81014 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64946959826 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81014_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81014_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
