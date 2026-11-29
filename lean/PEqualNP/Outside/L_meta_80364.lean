import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80364_aux

def circ : Circuit :=
  ⟨[⟨.and, [4, 7]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [3, 14]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [16, 18]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [13, 18]⟩, ⟨.and, [21, 22]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [24, 26]⟩, ⟨.or, [25, 27]⟩], 28⟩

end PEqualNP.Outside.L_meta_80364_aux

theorem PEqualNP.Outside.L_meta_80364 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21597122509 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80364_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80364_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
