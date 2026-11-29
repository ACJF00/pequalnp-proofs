import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76506_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [1, 16]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.or, [19, 10]⟩, ⟨.and, [2, 20]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [24, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [4, 26]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [28, 10]⟩, ⟨.or, [29, 11]⟩, ⟨.and, [5, 30]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [32, 21]⟩, ⟨.or, [33, 23]⟩, ⟨.or, [34, 27]⟩, ⟨.or, [35, 31]⟩], 36⟩

end PEqualNP.Outside.L_meta_76506_aux

theorem PEqualNP.Outside.L_meta_76506 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58993800803 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76506_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76506_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
