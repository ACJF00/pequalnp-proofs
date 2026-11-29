import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80504_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [8, 17]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [17, 20]⟩, ⟨.or, [12, 16]⟩, ⟨.and, [22, 23]⟩, ⟨.and, [19, 24]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [21, 27]⟩, ⟨.or, [1, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_80504_aux

theorem PEqualNP.Outside.L_meta_80504 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16409575399 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80504_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80504_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
