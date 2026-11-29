import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74369_aux

def circ : Circuit :=
  ⟨[⟨.and, [3, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_74369_aux

theorem PEqualNP.Outside.L_meta_74369 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808161 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74369_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74369_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
