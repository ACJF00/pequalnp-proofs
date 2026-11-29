import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80850_aux

def circ : Circuit :=
  ⟨[⟨.or, [10, 11]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 16]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 20]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [19, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_80850_aux

theorem PEqualNP.Outside.L_meta_80850 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7362289664 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80850_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80850_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
