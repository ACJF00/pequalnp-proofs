import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74465_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_74465_aux

theorem PEqualNP.Outside.L_meta_74465 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33013219 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74465_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74465_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
