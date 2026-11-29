import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74511_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [4, 16]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 15]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [19, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_74511_aux

theorem PEqualNP.Outside.L_meta_74511 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33139941 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74511_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74511_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
