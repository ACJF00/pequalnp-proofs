import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_116262_aux

def circ : Circuit :=
  ⟨[⟨.not, [8]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [12, 15]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [16]⟩, ⟨.or, [18, 19]⟩, ⟨.and, [17, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_116262_aux

theorem PEqualNP.Outside.L_meta_116262 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17280227 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_116262_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_116262_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
