import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76307_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [20, 4]⟩, ⟨.or, [21, 5]⟩, ⟨.and, [22, 9]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [24, 10]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [26, 11]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_76307_aux

theorem PEqualNP.Outside.L_meta_76307 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17045769725 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76307_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76307_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
