import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80260_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 7]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [3, 17]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [11, 23]⟩, ⟨.and, [21, 24]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [13, 19]⟩, ⟨.or, [27, 28]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [29, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_80260_aux

theorem PEqualNP.Outside.L_meta_80260 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9796900486 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80260_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80260_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
