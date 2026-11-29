import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74673_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74673_aux

theorem PEqualNP.Outside.L_meta_74673 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33541479 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74673_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74673_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
