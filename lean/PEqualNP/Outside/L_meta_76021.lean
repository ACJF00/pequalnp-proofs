import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76021_aux

def circ : Circuit :=
  ⟨[⟨.or, [2, 10]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [14, 21]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [18, 23]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [19, 25]⟩, ⟨.or, [22, 26]⟩, ⟨.or, [20, 27]⟩, ⟨.or, [24, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_76021_aux

theorem PEqualNP.Outside.L_meta_76021 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57462781827 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76021_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76021_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
