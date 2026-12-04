import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22387_aux

theorem split3 {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, ¬ (p x = true ∧ q x = true)) :
    xs.countP p + xs.countP q + xs.countP (fun x => !(p x || q x)) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [List.countP_cons, List.length_cons]
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

end PEqualNP.Outside.L_lib_22387_aux

theorem PEqualNP.Outside.L_lib_22387 : ∀ (α : Type) (xs : List α) (p q r s : α → Bool) (t : Nat),
  (∀ x ∈ xs, ¬ (p x = true ∧ q x = true)) →
  (∀ x ∈ xs, ¬ (r x = true ∧ s x = true)) →
  let base := xs.length
  let a := xs.countP p + xs.countP q
  let b := xs.countP r + xs.countP s
  let y := xs.countP (fun x => !(p x || q x))
  let n := xs.countP (fun x => !(r x || s x))
  (if t ≤ y then (1 : Int) else 0) - (if t ≤ n then 1 else 0) =
    (if t+a ≤ base ∧ base < t+b then 1 else 0) -
    (if t+b ≤ base ∧ base < t+a then 1 else 0) := by
  intro α xs p q r s t h1 h2
  have e1 := PEqualNP.Outside.L_lib_22387_aux.split3 xs p q h1
  have e2 := PEqualNP.Outside.L_lib_22387_aux.split3 xs r s h2
  dsimp only
  split_ifs <;> omega
