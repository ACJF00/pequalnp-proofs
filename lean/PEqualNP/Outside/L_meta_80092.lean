import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80092_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [8, 19]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [6, 18]⟩, ⟨.or, [21, 22]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [23, 24]⟩, ⟨.and, [20, 25]⟩, ⟨.or, [26, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_80092_aux

theorem PEqualNP.Outside.L_meta_80092 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23375643572 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80092_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80092_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
