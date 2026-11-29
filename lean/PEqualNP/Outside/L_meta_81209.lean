import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_81209_aux

def circ : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 2]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [22, 10]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [24, 5]⟩, ⟨.and, [25, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [27, 17]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩], 31⟩

end PEqualNP.Outside.L_meta_81209_aux

theorem PEqualNP.Outside.L_meta_81209 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43331472157 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_81209_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_81209_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
