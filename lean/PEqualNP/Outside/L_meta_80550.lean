import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_80550_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 10]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [2, 15]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [14, 18]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [3, 17]⟩, ⟨.and, [16, 24]⟩, ⟨.or, [19, 25]⟩, ⟨.or, [11, 26]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [27, 28]⟩], 29⟩

end PEqualNP.Outside.L_meta_80550_aux

theorem PEqualNP.Outside.L_meta_80550 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58549554169 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_80550_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_80550_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
