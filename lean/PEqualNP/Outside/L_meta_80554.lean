import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80554_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [1, 20]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [3, 22]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [15, 18]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_80554_aux

theorem PEqualNP.Outside.L_meta_80554 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21664234244 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80554_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80554_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
