import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_91213_aux
open PEqualNP.CircuitLowerBounds

def A (a b : ℕ) : Gate := ⟨GateOp.and, [a, b]⟩
def O (a b : ℕ) : Gate := ⟨GateOp.or, [a, b]⟩

def gs : List Gate :=
  [A 0 1, O 0 1, A 3 4, O 3 4, A 2 8, O 2 8, A 9 7, O 9 7, A 6 10, O 6 10,
   A 5 12, O 5 12, A 15 11, O 15 11, A 13 16, O 13 16, A 19 18, O 19 18,
   A 2 4, O 2 4, A 6 24, O 5 25, O 26 23]

def outs (j : Fin 19) : ℕ :=
  [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 27].getD (j : ℕ) 0

def tabs : List ℕ :=
  [2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840,
   4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944,
   4008241280, 4294901480, 3900735488, 4276676736, 4278118632]

theorem idx : ∀ (k : ℕ) (g : Gate), gs[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k := by
  intro k g h
  match k, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h | 11, h
  | 12, h | 13, h | 14, h | 15, h | 16, h | 17, h | 18, h | 19, h | 20, h | 21, h | 22, h =>
    simp only [gs, A, O, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    subst h; decide
  | k + 23, h => simp [gs] at h

theorem ops : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [gs, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    | h | h | h <;> subst h <;> simp [A, O]

theorem evalb : ∀ (j : Fin 19) (b0 b1 b2 b3 b4 : Bool),
    Circuit.eval ⟨gs, outs j⟩ [b0, b1, b2, b3, b4] =
      Nat.testBit (tabs.getD (j : ℕ) 0)
        ((if b0 = true then 1 else 0) + (if b1 = true then 2 else 0) +
         (if b2 = true then 4 else 0) + (if b3 = true then 8 else 0) +
         (if b4 = true then 16 else 0)) := by
  decide

end PEqualNP.Outside.L_meta_91213_aux

open PEqualNP.Outside.L_meta_91213_aux in
theorem PEqualNP.Outside.L_meta_91213 : ∃ f : Fin 19 → (Fin 5 → Bool) → Bool, (∀ (j : Fin 19) (x : Fin 5 → Bool), f j x = Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0))) ∧ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 19 → ℕ), gates.length ≤ 23 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 19) (x : Fin 5 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) := by
  refine ⟨fun j x => Nat.testBit ([2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 5 => if x i = true then 2 ^ (i : ℕ) else 0)), fun _ _ => rfl, gs, outs, by decide, idx, ops, ?_⟩
  intro j x
  have h := evalb j (x 0) (x 1) (x 2) (x 3) (x 4)
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_five] at h ⊢
  exact h
