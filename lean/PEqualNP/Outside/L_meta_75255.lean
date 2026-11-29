import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75255_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [10, 18]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [19, 20]⟩, ⟨.and, [3, 6]⟩, ⟨.not, [22]⟩, ⟨.and, [21, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_75255_aux

theorem PEqualNP.Outside.L_meta_75255 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33213923 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75255_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75255_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
