import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80172_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [14, 16]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [1, 18]⟩, ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_80172_aux

theorem PEqualNP.Outside.L_meta_80172 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 123015106 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80172_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80172_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
