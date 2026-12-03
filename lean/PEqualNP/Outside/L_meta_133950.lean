import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_133950_aux

def circ : Circuit :=
  ⟨[⟨.and, [1, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.and, [13, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_133950_aux

theorem PEqualNP.Outside.L_meta_133950 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561057 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_133950_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_133950_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
