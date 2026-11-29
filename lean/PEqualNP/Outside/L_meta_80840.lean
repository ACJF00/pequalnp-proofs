import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80840_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [19, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [5, 24]⟩, ⟨.or, [16, 20]⟩, ⟨.or, [26, 23]⟩, ⟨.or, [27, 25]⟩], 28⟩

end PEqualNP.Outside.L_meta_80840_aux

theorem PEqualNP.Outside.L_meta_80840 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9810208166 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80840_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80840_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
