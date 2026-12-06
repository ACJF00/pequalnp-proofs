import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_901_aux
open PEqualNP.CircuitLowerBounds

inductive Le : List Bool → List Bool → Prop
  | nil : Le [] []
  | cons {a b : Bool} {l l' : List Bool} : (a = true → b = true) → Le l l' → Le (a :: l) (b :: l')

theorem Le.append {l1 l2 m1 m2 : List Bool} (h : Le l1 l2) (hm : Le m1 m2) :
    Le (l1 ++ m1) (l2 ++ m2) := by
  induction h with
  | nil => simpa using hm
  | cons hab _ ih => exact Le.cons hab ih

theorem Le.getD {l l' : List Bool} (h : Le l l') :
    ∀ i, l.getD i false = true → l'.getD i false = true := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hab _ ih =>
    intro i hi
    cases i with
    | zero => simpa using hab (by simpa using hi)
    | succ i => simpa using ih i (by simpa using hi)

theorem le_ofFn : ∀ (n : ℕ) (x y : Fin n → Bool), (∀ i, x i = true → y i = true) →
    Le (List.ofFn x) (List.ofFn y)
  | 0, x, y, _ => by simpa using Le.nil
  | n+1, x, y, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact Le.cons (h 0) (le_ofFn n _ _ (fun i => h i.succ))

def val (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [val w g]

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = C.gates.foldl step x := rfl

theorem val_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) {w w' : List Bool}
    (h : Le w w') : val w g = true → val w' g = true := by
  unfold val
  rcases hg with hg | hg <;> rw [hg]
  · intro hx
    simp [GateOp.eval] at hx ⊢
    intro i hi
    exact h.getD i (hx i hi)
  · intro hx
    simp [GateOp.eval] at hx ⊢
    obtain ⟨i, hi, hx⟩ := hx
    exact ⟨i, hi, h.getD i hx⟩

theorem val_anti (g : Gate) (hg : g.op = GateOp.not) {w w' : List Bool}
    (h : Le w w') : val w' g = true → val w g = true := by
  unfold val
  rw [hg]
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons i t =>
    simp only [GateOp.eval, List.map_cons, List.headD_cons]
    intro hx
    cases hw : w.getD i false
    · rfl
    · have := h.getD i hw
      simp_all

theorem step_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) {w w' : List Bool}
    (h : Le w w') : Le (step w g) (step w' g) :=
  Le.append h (Le.cons (val_mono g hg h) Le.nil)

theorem fold_mono : ∀ (gs : List Gate) (w w' : List Bool),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) → Le w w' →
    Le (gs.foldl step w) (gs.foldl step w')
  | [], w, w', _, h => h
  | g :: gs, w, w', hops, h => by
    simp only [List.foldl_cons]
    exact fold_mono gs _ _ (fun g' hg' => hops g' (List.mem_cons_of_mem _ hg'))
      (step_mono g (hops g (List.mem_cons_self ..)) h)

theorem key : ∀ (gs : List Gate) (w0 w1 w2 w3 : List Bool),
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    (gs.filter (fun g => g.op.eval [true] = false)).length ≤ 1 →
    Le w0 w1 → Le w1 w2 → Le w2 w3 →
    Le (gs.foldl step w0) (gs.foldl step w1) ∨ Le (gs.foldl step w2) (gs.foldl step w3)
  | [], w0, w1, w2, w3, _, _, h01, _, _ => Or.inl h01
  | g :: gs, w0, w1, w2, w3, hops, hcnt, h01, h12, h23 => by
    simp only [List.foldl_cons]
    have hops' : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not :=
      fun g' hg' => hops g' (List.mem_cons_of_mem _ hg')
    rcases hops g (List.mem_cons_self ..) with hg | hg | hg
    · have hc : (gs.filter (fun g => g.op.eval [true] = false)).length ≤ 1 := by
        simpa [List.filter_cons, hg, GateOp.eval] using hcnt
      exact key gs _ _ _ _ hops' hc (step_mono g (Or.inl hg) h01)
        (step_mono g (Or.inl hg) h12) (step_mono g (Or.inl hg) h23)
    · have hc : (gs.filter (fun g => g.op.eval [true] = false)).length ≤ 1 := by
        simpa [List.filter_cons, hg, GateOp.eval] using hcnt
      exact key gs _ _ _ _ hops' hc (step_mono g (Or.inr hg) h01)
        (step_mono g (Or.inr hg) h12) (step_mono g (Or.inr hg) h23)
    · have hc : (gs.filter (fun g => g.op.eval [true] = false)).length = 0 := by
        rw [List.filter_cons_of_pos (by simp [hg, GateOp.eval]), List.length_cons] at hcnt
        omega
      have hfree : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or := by
        intro g' hg'
        rcases hops' g' hg' with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exfalso
          have hm : g' ∈ gs.filter (fun g => g.op.eval [true] = false) := by
            rw [List.mem_filter]
            exact ⟨hg', by simp [h, GateOp.eval]⟩
          have := List.length_pos_of_mem hm
          omega
      cases hv1 : val w1 g with
      | true =>
        left
        exact fold_mono gs _ _ hfree (Le.append h01 (Le.cons (fun _ => hv1) Le.nil))
      | false =>
        right
        have hv2 : val w2 g = false := by
          cases hv : val w2 g
          · rfl
          · have := val_anti g hg h12 hv
            simp_all
        have hv3 : val w3 g = false := by
          cases hv : val w3 g
          · rfl
          · have := val_anti g hg h23 hv
            simp_all
        refine fold_mono gs _ _ hfree (Le.append h23 (Le.cons ?_ Le.nil))
        intro hx
        rw [hv2] at hx
        exact absurd hx (by simp)

end PEqualNP.Outside.L_clb_901_aux

open PEqualNP.Outside.L_clb_901_aux in
theorem PEqualNP.Outside.L_clb_901 : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (x0 x1 x2 x3 : Fin n → Bool), PEqualNP.MetaComplexity.FanInTwo C → (∀ i : Fin n, x0 i = true → x1 i = true) → (∀ i : Fin n, x1 i = true → x2 i = true) → (∀ i : Fin n, x2 i = true → x3 i = true) → C.eval (List.ofFn x0) = true → C.eval (List.ofFn x1) = false → C.eval (List.ofFn x2) = true → C.eval (List.ofFn x3) = false → 2 ≤ (C.gates.filter (fun g => g.op.eval [true] = false)).length := by
  intro n C x0 x1 x2 x3 hfan h01 h12 h23 e0 e1 e2 e3
  by_contra hlt
  have hle : (C.gates.filter (fun g => g.op.eval [true] = false)).length ≤ 1 := by omega
  have hops : ∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.not := by
    intro g hg
    have := (hfan g hg).1
    simpa [Set.mem_insert_iff] using this
  unfold PEqualNP.CircuitLowerBounds.Circuit.eval at e0 e1 e2 e3
  rw [wires_eq] at e0 e1 e2 e3
  rcases key C.gates _ _ _ _ hops hle (le_ofFn n _ _ h01) (le_ofFn n _ _ h12)
    (le_ofFn n _ _ h23) with h | h
  · have := h.getD C.output e0
    rw [e1] at this
    exact absurd this (by simp)
  · have := h.getD C.output e2
    rw [e3] at this
    exact absurd this (by simp)
