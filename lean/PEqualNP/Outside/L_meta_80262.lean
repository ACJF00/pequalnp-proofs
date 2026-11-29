import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80262_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [2, 14]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [8, 19]⟩, ⟨.or, [9, 21]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [22, 24]⟩, ⟨.and, [18, 23]⟩, ⟨.or, [25, 26]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [27, 30]⟩], 31⟩

end PEqualNP.Outside.L_meta_80262_aux

theorem PEqualNP.Outside.L_meta_80262 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48272042559 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80262_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80262_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
