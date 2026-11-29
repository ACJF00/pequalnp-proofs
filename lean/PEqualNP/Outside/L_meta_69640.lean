import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_69640_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [2, 18]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [22, 10]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_69640_aux

theorem PEqualNP.Outside.L_meta_69640 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29572610704 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_69640_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_69640_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
