import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75984_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 8]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [15, 9]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [2, 17]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [4, 20]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [5, 22]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 23]⟩], 28⟩

end PEqualNP.Outside.L_meta_75984_aux

theorem PEqualNP.Outside.L_meta_75984 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20371858180 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75984_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75984_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
