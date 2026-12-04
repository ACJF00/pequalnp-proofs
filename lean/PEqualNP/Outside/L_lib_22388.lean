import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Field.Rat
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_22388_aux

theorem pt (p : Nat → Rat) (d : Rat) (a w : Nat)
    (h : ∀ j, j+1 < w → ((-d) ≤ p (a+j+1) - p (a+j) ∧ p (a+j+1) - p (a+j) ≤ d)) :
    ∀ j, j < w → (-((j:Rat)*d) ≤ p (a+j) - p a ∧ p (a+j) - p a ≤ (j:Rat)*d) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := h k hk
    have e : a + (k+1) = a + k + 1 := by omega
    rw [e]
    push_cast
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem sm (p : Nat → Rat) (d : Rat) (a w : Nat)
    (h : ∀ j, j+1 < w → ((-d) ≤ p (a+j+1) - p (a+j) ∧ p (a+j+1) - p (a+j) ≤ d)) :
    ∀ m, m ≤ w →
      (-((m:Rat)*((m:Rat)-1)*d) ≤ 2*(((List.range m).map (fun j => p (a+j))).sum - (m:Rat) * p a) ∧
       2*(((List.range m).map (fun j => p (a+j))).sum - (m:Rat) * p a) ≤ (m:Rat)*((m:Rat)-1)*d) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := pt p d a w h k (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast
    have e1 : ((k:Rat)+1)*((k:Rat)+1-1)*d = (k:Rat)*((k:Rat)-1)*d + 2*((k:Rat)*d) := by ring
    rw [e1]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

end PEqualNP.Outside.L_lib_22388_aux

theorem PEqualNP.Outside.L_lib_22388 : ∀ (p : Nat → Rat) (d : Rat) (a w : Nat),
  (∀ j, j+1 < w →
    let h := p (a+j+1) - p (a+j)
    ((-d) ≤ h ∧ h ≤ d)) →
  let total := ((List.range w).map (fun j => p (a+j))).sum
  let error := total - (w : Rat) * p a
  let bound := (w : Rat) * ((w : Rat)-1) * d
  ((-bound) ≤ 2*error ∧ 2*error ≤ bound) := by
  intro p d a w h
  exact PEqualNP.Outside.L_lib_22388_aux.sm p d a w h w le_rfl
