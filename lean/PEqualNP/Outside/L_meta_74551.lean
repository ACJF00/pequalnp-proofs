import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74551_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [18, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_74551_aux

theorem PEqualNP.Outside.L_meta_74551 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144237 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74551_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74551_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
