import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74527_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 7]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [4, 19]⟩, ⟨.or, [15, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74527_aux

theorem PEqualNP.Outside.L_meta_74527 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33142183 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74527_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74527_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
