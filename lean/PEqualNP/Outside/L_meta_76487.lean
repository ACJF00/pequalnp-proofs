import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76487_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [18, 3]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [20, 8]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [3, 25]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_76487_aux

theorem PEqualNP.Outside.L_meta_76487 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14534469993 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76487_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76487_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
