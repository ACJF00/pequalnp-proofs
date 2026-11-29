import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76359_aux

def circ : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [19, 8]⟩, ⟨.or, [18, 3]⟩, ⟨.and, [21, 9]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [23, 10]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_76359_aux

theorem PEqualNP.Outside.L_meta_76359 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40028989246 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76359_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76359_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
