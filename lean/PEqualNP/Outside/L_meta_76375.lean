import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76375_aux

def circ : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [18, 8]⟩, ⟨.or, [16, 5]⟩, ⟨.and, [20, 9]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [24, 11]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 21]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_76375_aux

theorem PEqualNP.Outside.L_meta_76375 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31847744207 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76375_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76375_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
