import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74872_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [1, 15]⟩, ⟨.not, [18]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 20]⟩, ⟨.or, [19, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_74872_aux

theorem PEqualNP.Outside.L_meta_74872 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29080673 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74872_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74872_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
