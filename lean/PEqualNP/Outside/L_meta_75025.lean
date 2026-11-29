import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_75025_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [12, 16]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_75025_aux

theorem PEqualNP.Outside.L_meta_75025 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808099 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_75025_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_75025_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
