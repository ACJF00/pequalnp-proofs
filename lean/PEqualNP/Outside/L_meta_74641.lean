import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74641_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [15, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74641_aux

theorem PEqualNP.Outside.L_meta_74641 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33414631 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74641_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74641_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
