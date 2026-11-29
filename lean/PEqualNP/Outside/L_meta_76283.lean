import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76283_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [18, 9]⟩, ⟨.and, [1, 19]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [21, 6]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [0, 23]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 24]⟩], 28⟩

end PEqualNP.Outside.L_meta_76283_aux

theorem PEqualNP.Outside.L_meta_76283 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35977134994 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76283_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76283_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
