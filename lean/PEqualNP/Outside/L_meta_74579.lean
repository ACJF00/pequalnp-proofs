import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74579_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 6]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [7, 14]⟩, ⟨.or, [5, 18]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [16, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_74579_aux

theorem PEqualNP.Outside.L_meta_74579 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213867 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74579_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74579_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
