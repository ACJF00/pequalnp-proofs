import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_76386_aux

def circ : Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [18, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [14, 11]⟩, ⟨.and, [4, 23]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [20, 8]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [17, 22]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 27]⟩], 30⟩

end PEqualNP.Outside.L_meta_76386_aux

theorem PEqualNP.Outside.L_meta_76386 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50042077139 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_76386_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_76386_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
