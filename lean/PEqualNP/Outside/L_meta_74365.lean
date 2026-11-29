import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74365_aux

def circ : Circuit :=
  ⟨[⟨.and, [2, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [11, 17]⟩, ⟨.or, [14, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_74365_aux

theorem PEqualNP.Outside.L_meta_74365 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808035 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74365_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74365_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
