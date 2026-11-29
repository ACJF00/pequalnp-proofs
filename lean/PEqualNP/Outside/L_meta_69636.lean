import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69636_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [13, 10]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [20, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [5, 22]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_69636_aux

theorem PEqualNP.Outside.L_meta_69636 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21524451902 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69636_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69636_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
