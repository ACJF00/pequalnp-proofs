import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76355_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [3, 23]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [4, 25]⟩, ⟨.or, [16, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

end PEqualNP.Outside.L_meta_76355_aux

theorem PEqualNP.Outside.L_meta_76355 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36042173487 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76355_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76355_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
