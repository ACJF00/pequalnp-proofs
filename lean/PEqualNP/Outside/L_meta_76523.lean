import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76523_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [5, 17]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [23, 21]⟩, ⟨.or, [24, 22]⟩], 25⟩

end PEqualNP.Outside.L_meta_76523_aux

theorem PEqualNP.Outside.L_meta_76523 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58663895305 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76523_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76523_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
