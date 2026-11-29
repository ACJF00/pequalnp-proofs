import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80794_aux

def circ : Circuit :=
  ⟨[⟨.or, [3, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [8, 19]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [3, 18]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩

end PEqualNP.Outside.L_meta_80794_aux

theorem PEqualNP.Outside.L_meta_80794 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20811843024 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80794_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80794_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
