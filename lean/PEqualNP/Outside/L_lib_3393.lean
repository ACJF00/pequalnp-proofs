import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3393_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs


def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (b u : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → ℕ → List α → Prop, P 0 0 [y] →
    (∀ {i j xs zs}, List.Perm xs zs → P i j xs → P i j zs) →
    (∀ {i j a r} (save : Bool), P i j (inv a :: kept save a r) → P i (j + 1) (a :: r)) →
    (∀ {i j a b r} (c ka kb : Bool),
      P i j ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (i + 1) j (a :: b :: r)) → P b u ws

section
variable {α : Type} {inv : α → α} {meet join : α → α → α} {y : α}

theorem Run.done : Run inv meet join y 0 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {i j xs zs} (p : List.Perm xs zs) (h : Run inv meet join y i j xs) :
    Run inv meet join y i j zs := fun P d q u b => q p (h P d q u b)

theorem Run.one {i j a r} (save : Bool)
    (h : Run inv meet join y i j (inv a :: kept save a r)) :
    Run inv meet join y i (j + 1) (a :: r) := fun P d q u b => u save (h P d q u b)

theorem Run.two {i j a b r} (c ka kb : Bool)
    (h : Run inv meet join y i j ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (i + 1) j (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by
  cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by
  cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_nil (w : List Bool) : wiresFrom [] w = w := rfl

theorem wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem wiresFrom_append (gs₁ gs₂ : List Gate) (w : List Bool) :
    wiresFrom (gs₁ ++ gs₂) w = wiresFrom gs₂ (wiresFrom gs₁ w) :=
  List.foldl_append

theorem length_wiresFrom (gs : List Gate) : ∀ w : List Bool,
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs with
  | nil => intro w; simp [wiresFrom]
  | cons g gs ih =>
    intro w
    rw [wiresFrom_cons, ih]
    simp
    omega

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    exact ⟨[g.op.eval (g.inputs.map fun i => w.getD i false)] ++ t, by
      rw [wiresFrom_cons, ht, List.append_assoc]⟩

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht⟩ := wiresFrom_prefix gs w
  rw [ht]
  exact List.getD_append _ _ _ _ h

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem split_at (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hgp : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp [hlt.le]⟩
  calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
    _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hlt]
    _ = gs.take p ++ g :: gs.drop (p + 1) := by rw [hgp]

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def SCleanGate (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ j ≠ k ∧ g.inputs = [j, k])

theorem SCleanGate.lt {m : ℕ} {g : Gate} (h : SCleanGate m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, _, hin⟩ <;> rw [hin] <;> simp_all

def SCleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → SCleanGate (n + p) g

def statVal (w : List Bool) : Sum Bool ℕ → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Sum Bool ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Sum Bool ℕ, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Sum Bool ℕ, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def simpNot (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List (Sum Bool ℕ) → Option Gate × Sum Bool ℕ
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, if c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] =>
      if j = k then (none, Sum.inr j) else (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ)) : Option Gate × Sum Bool ℕ :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ))
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, SCleanGate m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpAnd] at hg
    · cases a <;> simp [simpAnd] at hg
    · cases a <;> cases b <;> simp only [simpAnd, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inl rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpAnd] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [simpOr] at hg
    · cases a <;> simp [simpOr] at hg
    · cases a <;> cases b <;> simp only [simpOr, Option.mem_def] at hg
      all_goals try contradiction
      rename_i j k
      by_cases hjk : j = k
      · simp [hjk] at hg
      · simp only [hjk, ite_false, Option.some.injEq] at hg
        subst hg
        exact Or.inr ⟨Or.inr rfl, j, k, hv (Sum.inr j) (by simp), hv (Sum.inr k) (by simp), hjk, rfl⟩
    · simp [simpOr] at hg
  · rcases ins with _ | ⟨a, l⟩
    · simp [simpNot] at hg
    · cases a <;> simp only [simpNot, Option.mem_def] at hg
      · contradiction
      · rename_i j
        cases hg
        exact Or.inl ⟨rfl, j, hv (Sum.inr j) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List (Sum Bool ℕ)) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b
      · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
      · rename_i c j; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j c; cases c <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
      · rename_i j k
        by_cases hjk : j = k
        · subst hjk
          simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
        · simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def simpStep (n : ℕ) (acc : List (Sum Bool ℕ) × List Gate) (g : Gate) :
    List (Sum Bool ℕ) × List Gate :=
  let r := simplify g.op (n + acc.2.length)
    (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
  (acc.1 ++ [r.2], acc.2 ++ r.1.toList)

def simpPass (n : ℕ) (gs : List Gate) (acc : List (Sum Bool ℕ) × List Gate) :
    List (Sum Bool ℕ) × List Gate :=
  gs.foldl (simpStep n) acc

theorem simpPass_len (n : ℕ) (gs : List Gate) : ∀ acc : List (Sum Bool ℕ) × List Gate,
    (simpPass n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [simpPass]
  | cons g gs ih =>
    intro acc
    have h1 := ih (simpStep n acc g)
    have h2 : (simpStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [simpStep, List.length_append]
      cases (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 <;> simp
    have h3 : simpPass n (g :: gs) acc = simpPass n gs (simpStep n acc g) := rfl
    rw [h3, List.length_cons]
    omega

def SimpInv (n : ℕ) (x : List Bool) (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate) : Prop :=
  acc.1.length = w.length ∧
  SCleanL n acc.2 ∧
  ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 x) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem simpPass_inv (n : ℕ) (x : List Bool) (hx : x.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List (Sum Bool ℕ) × List Gate),
      (∀ g ∈ gs,
        (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      SimpInv n x w acc →
      SimpInv n x (wiresFrom gs w) (simpPass n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (simpStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hcl, hi⟩ := h
    set w' := wiresFrom acc.2 x with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hx]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hvins : ∀ s ∈ ins, statValid (n + acc.2.length) s := by
      intro s hs
      obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
      exact (hi a).1
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by rw [lw']; exact hvins)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) x = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht⟩ := wiresFrom_prefix r.1.toList w'
    have hcl' : SCleanL n (acc.2 ++ r.1.toList) := by
      intro p g' hpg'
      cases hr1 : r.1 with
      | none =>
        rw [hr1] at hpg'
        simp only [Option.toList_none, List.append_nil] at hpg'
        exact hcl p g' hpg'
      | some g0 =>
        rw [hr1] at hpg'
        simp only [Option.toList_some] at hpg'
        by_cases hp : p < acc.2.length
        · rw [List.getElem?_append_left hp] at hpg'
          exact hcl p g' hpg'
        · have hpe : p = acc.2.length := by
            have := (List.getElem?_eq_some_iff.1 hpg').1
            simp at this
            omega
          subst hpe
          rw [List.getElem?_append_right le_rfl] at hpg'
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hpg'
          subst hpg'
          exact simplify_clean g.op (n + acc.2.length) ins hvins g0 (by simp [← hr, hr1])
    refine ⟨by simp [simpStep, hl], hcl', ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) x) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_len _ _ _ _ rfl, hl, getD_snoc_len _ _ _ _ rfl]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2


def nb (gs : List Gate) : ℕ :=
  (gs.map Gate.op).countP (fun o => match o with | GateOp.not => false | _ => true)
def nu (gs : List Gate) : ℕ :=
  (gs.map Gate.op).countP (fun o => match o with | GateOp.not => true | _ => false)

theorem simplify_op (op : GateOp) (m : ℕ) (ins : List (Sum Bool ℕ)) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  unfold simplify at hg
  split at hg
  · unfold simpAnd at hg
    split at hg <;> (try split at hg) <;> simp at hg <;> subst hg <;> rfl
  · unfold simpOr at hg
    split at hg <;> (try split at hg) <;> simp at hg <;> subst hg <;> rfl
  · unfold simpNot at hg
    split at hg <;> simp at hg <;> subst hg <;> rfl
  · simp at hg

theorem simpPass_ops (n : ℕ) (gs : List Gate) : ∀ acc : List (Sum Bool ℕ) × List Gate,
    ((simpPass n gs acc).2.map Gate.op).Sublist (acc.2.map Gate.op ++ gs.map Gate.op) := by
  induction gs with
  | nil => intro acc; simp [simpPass]
  | cons g gs ih =>
    intro acc
    refine (ih (simpStep n acc g)).trans ?_
    have hop := simplify_op g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    simp only [simpStep]
    generalize simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) = r at hop ⊢
    rcases r with ⟨_ | g0, s⟩
    · simp only [Option.toList_none, List.append_nil, List.map_cons]
      exact (List.sublist_cons_self _ _).append_left _
    · have := hop g0 rfl
      simp [this]


theorem exists_sclean {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (C : Circuit)
    (hfan : FanInTwo C) (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ gs o, (gs.map Gate.op).Sublist (C.gates.map Gate.op) ∧ SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  have hok : ∀ g ∈ C.gates,
      (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    refine ⟨?_, hlen⟩
    rcases hop with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  set init : List (Sum Bool ℕ) := List.ofFn fun i : Fin n => Sum.inr i.val
  set acc := simpPass n C.gates (init, [])
  have hinit : ∀ x : Fin n → Bool, SimpInv n (List.ofFn x) (List.ofFn x) (init, []) := by
    intro x
    refine ⟨by simp [init], by intro p g hg; simp at hg, ?_⟩
    intro i
    by_cases hi : i < n
    · simp [init, hi, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by simp [init]; omega),
          List.getD_eq_default _ _ (by simp; omega)]
      exact ⟨trivial, rfl⟩
  have hinv : ∀ x : Fin n → Bool,
      SimpInv n (List.ofFn x) (wiresFrom C.gates (List.ofFn x)) acc := fun x =>
    simpPass_inv n (List.ofFn x) (by simp) C.gates (List.ofFn x) (init, []) hok (hinit x)
  have hlen : (acc.2.map Gate.op).Sublist (C.gates.map Gate.op) := by
    simpa using simpPass_ops n C.gates (init, [])
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have h1 := ((hinv y).2.2 C.output).2
    have h2 := ((hinv y').2.2 C.output).2
    rw [hst] at h1 h2
    have e1 : wiresFrom C.gates (List.ofFn y) = C.wires (List.ofFn y) := rfl
    have e2 : wiresFrom C.gates (List.ofFn y') = C.wires (List.ofFn y') := rfl
    rw [← hev y, ← hev y']
    show (C.wires (List.ofFn y)).getD C.output false = (C.wires (List.ofFn y')).getD C.output false
    rw [← e1, ← e2, ← h1, ← h2]
    rfl
  | inr o =>
    obtain ⟨y, _, _⟩ := hnc
    have ho : o < n + acc.2.length := by
      have hv := ((hinv y).2.2 C.output).1
      rw [hst] at hv
      exact hv
    refine ⟨acc.2, o, hlen, (hinv y).2.1, ho, ?_⟩
    intro x
    have hv := ((hinv x).2.2 C.output).2
    rw [hst] at hv
    have e1 : wiresFrom C.gates (List.ofFn x) = C.wires (List.ofFn x) := rfl
    rw [← hev x]
    show (wiresFrom acc.2 (List.ofFn x)).getD o false = (C.wires (List.ofFn x)).getD C.output false
    rw [← e1, ← hv]
    rfl


def redir (m a : ℕ) : ℕ := if m < a then a - 1 else a

theorem redir_lt {m b a : ℕ} (hm : m ≤ b) (ha : a < b + 1) (hne : a ≠ m) : redir m a < b := by
  unfold redir
  split <;> omega

theorem redir_inj {m a b : ℕ} (ha : a ≠ m) (hb : b ≠ m) (heq : redir m a = redir m b) :
    a = b := by
  unfold redir at heq
  split at heq <;> split at heq <;> omega

theorem getD_drop_wire (w₁ u : List Bool) (b : Bool) (a : ℕ) (hne : a ≠ w₁.length) :
    (w₁ ++ u).getD (redir w₁.length a) false = (w₁ ++ [b] ++ u).getD a false := by
  unfold redir
  by_cases hlt : w₁.length < a
  · simp only [hlt, ite_true]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    have hlen : (w₁ ++ [b]).length = w₁.length + 1 := by simp
    rw [List.getElem?_append_right (by omega), hlen]
    congr 2
    omega
  · simp only [hlt, ite_false]
    have ha : a < w₁.length := by omega
    rw [List.getD_append _ _ _ _ ha]
    rw [List.append_assoc, List.getD_append _ _ _ _ ha]

theorem wiresFrom_drop_dead (w₁ : List Bool) (b : Bool) (post : List Gate) :
    ∀ u : List Bool,
      (∀ g ∈ post, w₁.length ∉ g.inputs) →
      ∃ u',
        wiresFrom (post.map fun g => ⟨g.op, g.inputs.map (redir w₁.length)⟩) (w₁ ++ u) = w₁ ++ u' ∧
        wiresFrom post (w₁ ++ [b] ++ u) = w₁ ++ [b] ++ u' := by
  induction post with
  | nil => intro u _; exact ⟨u, rfl, rfl⟩
  | cons g gs ih =>
    intro u hdead
    have hg : w₁.length ∉ g.inputs := hdead g List.mem_cons_self
    have hmap : (g.inputs.map (redir w₁.length)).map (fun i => (w₁ ++ u).getD i false)
        = g.inputs.map (fun i => (w₁ ++ [b] ++ u).getD i false) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      exact getD_drop_wire w₁ u b a (fun e => hg (e ▸ ha))
    set c := g.op.eval (g.inputs.map fun i => (w₁ ++ [b] ++ u).getD i false)
    obtain ⟨u', h1, h2⟩ := ih (u ++ [c]) (fun g' hg' => hdead g' (List.mem_cons_of_mem _ hg'))
    refine ⟨u', ?_, ?_⟩
    · simp only [List.map_cons, wiresFrom_cons, hmap]
      rw [List.append_assoc]
      exact h1
    · rw [wiresFrom_cons, List.append_assoc, List.append_assoc]
      rw [← List.append_assoc w₁ [b] (u ++ [c])]
      exact h2

theorem erase_dead (n : ℕ) (gs : List Gate) (o p : ℕ) (hcl : SCleanL n gs)
    (ho : o < n + gs.length) (hp : p < gs.length) (hne : n + p ≠ o)
    (hdead : ∀ (q : ℕ) (g : Gate), gs[q]? = some g → n + p ∉ g.inputs) :
    ∃ gs' o', (gs'.map Gate.op).Sublist (gs.map Gate.op) ∧ gs'.length + 1 = gs.length ∧ SCleanL n gs' ∧ o' < n + gs'.length ∧
      ∀ x, val gs' n o' x = val gs n o x := by
  let gs' := gs.take p ++ (gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩
  let o' := redir (n + p) o
  have hlen' : gs'.length + 1 = gs.length := by
    simp [gs']
    omega
  have ho' : o' < n + gs'.length := redir_lt (by omega) (by omega) (Ne.symm hne)
  have hcl' : SCleanL n gs' := by
    intro q g hqg
    by_cases hqp : q < p
    · have h1 : gs'[q]? = gs[q]? := by
        simp only [gs']
        rw [List.getElem?_append_left (by simp; omega)]
        exact List.getElem?_take_of_lt hqp
      rw [h1] at hqg
      exact hcl q g hqg
    · have hlt' : q < gs'.length := (List.getElem?_eq_some_iff.1 hqg).1
      have hq1 : q + 1 < gs.length := by omega
      have h1 : gs'[q]? = ((gs.drop (p + 1)).map fun g => ⟨g.op, g.inputs.map (redir (n + p))⟩)[q - p]? := by
        simp only [gs']
        rw [List.getElem?_append_right (by simp; omega)]
        simp [Nat.min_eq_left (Nat.le_of_lt hp)]
      rw [h1, List.getElem?_map, List.getElem?_drop] at hqg
      have hidx : p + 1 + (q - p) = q + 1 := by omega
      rw [hidx] at hqg
      obtain ⟨g0, hg0, rfl⟩ := Option.map_eq_some_iff.1 hqg
      have hcl0 := hcl (q + 1) g0 hg0
      have hd0 := hdead (q + 1) g0 hg0
      rcases hcl0 with ⟨hop, j, hj, hin⟩ | ⟨hop, j, k, hj, hk, hjk, hin⟩
      · refine Or.inl ⟨hop, redir (n + p) j, ?_, by simp [hin]⟩
        exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
      · refine Or.inr ⟨hop, redir (n + p) j, redir (n + p) k, ?_, ?_, ?_, by simp [hin]⟩
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · exact redir_lt (by omega) (by omega) (fun e => hd0 (by rw [hin]; simp [e]))
        · intro heq
          exact hjk (redir_inj (fun e => hd0 (by rw [hin]; simp [e]))
            (fun e => hd0 (by rw [hin]; simp [e])) heq)
  have hsub : (gs'.map Gate.op).Sublist (gs.map Gate.op) := by
    have e : gs'.map Gate.op = (gs.take p ++ gs.drop (p + 1)).map Gate.op := by
      simp [gs', List.map_map, Function.comp_def]
    rw [e, ← List.eraseIdx_eq_take_drop_succ]
    exact (List.eraseIdx_sublist _ _).map _
  refine ⟨gs', o', hsub, hlen', hcl', ho', ?_⟩
  intro x
  unfold val
  have hsplit : gs = gs.take p ++ gs[p] :: gs.drop (p + 1) := by
    calc gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
      _ = gs.take p ++ gs[p] :: gs.drop (p + 1) := by rw [List.drop_eq_getElem_cons hp]
  set w₁ := wiresFrom (gs.take p) (List.ofFn x)
  have lw₁ : w₁.length = n + p := by
    rw [length_wiresFrom]
    simp [Nat.min_eq_left (Nat.le_of_lt hp)]
  have hdead_post : ∀ g ∈ gs.drop (p + 1), w₁.length ∉ g.inputs := by
    intro g hg
    obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
    rw [List.getElem_drop] at hgk
    rw [lw₁]
    have hlt_k : p + 1 + k < gs.length := by simp at hk; omega
    exact hdead (p + 1 + k) g (by rw [List.getElem?_eq_getElem hlt_k, hgk])
  set b := gs[p].op.eval (gs[p].inputs.map fun i => w₁.getD i false)
  obtain ⟨u', hu1, hu2⟩ := wiresFrom_drop_dead w₁ b (gs.drop (p + 1)) [] hdead_post
  have heq1 : wiresFrom gs' (List.ofFn x) = w₁ ++ u' := by
    simp only [gs', wiresFrom_append]
    rw [← lw₁]
    simpa [w₁] using hu1
  have heq2 : wiresFrom gs (List.ofFn x) = w₁ ++ [b] ++ u' := by
    conv_lhs => rw [hsplit]
    rw [wiresFrom_append, wiresFrom_cons]
    simpa [w₁, b] using hu2
  rw [heq1, heq2]
  show (w₁ ++ u').getD (redir (n + p) o) false = (w₁ ++ [b] ++ u').getD o false
  rw [← lw₁]
  exact getD_drop_wire w₁ u' b o (by rw [lw₁]; exact Ne.symm hne)


def Live (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live gs o (p + 1) a)) := by
  have hplt : p < gs.length := (List.getElem?_eq_some_iff.1 hg).1
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases hnd p hplt with h | ⟨q, g', hg', hin⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin⟩
        have := (hcl q g' hg').lt _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : SCleanL n gs) (ho : o < n + gs.length)
    (hnd : ∀ p, p < gs.length → n + p = o ∨ ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs) :
    ∀ d p, p + d = gs.length →
      Run (invF (n := n)) meetF joinF (val gs n o) (nb (gs.drop p)) (nu (gs.drop p))
        ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1
          omega
    have hd : gs.drop p = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd]
    exact Run.perm (hperm.map (val gs n)) Run.done
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    have IH := ih (p + 1) (by omega)
    have hstep := live_succ n gs o hcl hnd p g hg
    have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
      (mem_liveList _ _ _ _ _).2 ⟨(hcl p g hg).lt a ha, Or.inr ⟨p, le_rfl, g, hg, ha⟩⟩
    have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
      Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
    have hvg := val_gate n gs p g hg (hcl p g hg).lt
    have hnd0 := nodup_liveList gs n o p
    have hdrop : gs.drop p = g :: gs.drop (p + 1) := by
      rw [List.drop_eq_getElem_cons hplt, (List.getElem?_eq_some_iff.1 hg).2]
    rw [hdrop]
    rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hjk, hinp⟩
    · have hjm := hin j (by simp [hinp])
      have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
        List.perm_cons_erase hjm
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
        refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
        · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
          rw [mem_kept]
          rintro (⟨_, h⟩ | h)
          · exact hnew j hjm h.symm
          · exact hnew _ (List.mem_of_mem_erase h) rfl
        · intro a
          rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff]
          simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · by_cases haj : a = j
              · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
              · exact Or.inr (Or.inr ⟨haj, h1⟩)
          · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hjm, fun _ => h1⟩
            · exact Or.inr ⟨h2, fun h => absurd h h1⟩
      have hval : val gs n (n + p) = invF (val gs n j) := by
        funext x
        rw [hvg x, hop, hinp]
        simp [GateOp.eval, invF]
      have IH' := Run.perm (hp2.map (val gs n)) IH
      rw [List.map_cons, kept_map, hval] at IH'
      have e1 : nb (g :: gs.drop (p + 1)) = nb (gs.drop (p + 1)) := by simp [nb, hop]
      have e2 : nu (g :: gs.drop (p + 1)) = nu (gs.drop (p + 1)) + 1 := by simp [nu, hop]
      rw [e1, e2]
      exact Run.perm (hp1.map (val gs n)).symm (Run.one _ IH')
    · have hjm := hin j (by simp [hinp])
      have hkm := hin k (by simp [hinp])
      have hke : k ∈ (liveList gs n o p).erase j :=
        (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
      have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
      have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
      have hp1 : (liveList gs n o p).Perm
          (j :: k :: ((liveList gs n o p).erase j).erase k) :=
        (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
      have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
          a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
        intro a
        rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
      have hp2 : (liveList gs n o (p + 1)).Perm
          ((n + p) :: kept (decide (Live gs o (p + 1) j)) j
            (kept (decide (Live gs o (p + 1) k)) k
              (((liveList gs n o p).erase j).erase k))) := by
        refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
        · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
          · rw [mem_kept, mem_kept]
            rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
            · exact hnew j hjm h.symm
            · exact hnew k hkm h.symm
            · exact hnew _ ((hmr _).1 h).2.2 rfl
          · rw [hmr]; simp
          · rw [mem_kept, hmr]
            rintro (⟨_, h⟩ | h)
            · exact hjk h
            · exact h.2.1 rfl
        · intro a
          rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
          simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inl h
            · by_cases haj : a = j
              · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
              · by_cases hak : a = k
                · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
          · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hjm, fun _ => h1⟩
            · exact Or.inr ⟨hkm, fun _ => h1⟩
            · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
      have IH' := Run.perm (hp2.map (val gs n)) IH
      have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
          then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
        funext x
        rw [hvg x, hinp]
        rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval, meetF, joinF]
      rw [List.map_cons, kept_map, kept_map, hval] at IH'
      have e1 : nb (g :: gs.drop (p + 1)) = nb (gs.drop (p + 1)) + 1 := by
        rcases hop with h | h <;> simp [nb, h]
      have e2 : nu (g :: gs.drop (p + 1)) = nu (gs.drop (p + 1)) := by
        rcases hop with h | h <;> simp [nu, h]
      rw [e1, e2]
      exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')

theorem run_dep {n : ℕ} (k : Fin n) {y : BFn n} {i j : ℕ} {ws : List (BFn n)}
    (h : Run invF meetF joinF y i j ws)
    (hws : ∀ a ∈ ws, ∀ x, a (Function.update x k false) = a (Function.update x k true)) :
    ∀ x, y (Function.update x k false) = y (Function.update x k true) := by
  refine h (fun _ _ ws => (∀ a ∈ ws, ∀ x, a (Function.update x k false) =
      a (Function.update x k true)) → ∀ x, y (Function.update x k false) =
      y (Function.update x k true)) ?_ ?_ ?_ ?_ hws
  · intro h; exact h y (by simp)
  · intro i j xs zs hp ih hz; exact ih (fun a ha => hz a (hp.subset ha))
  · intro i j a r save ih hz
    apply ih
    intro c hc x
    simp only [List.mem_cons, mem_kept] at hc
    rcases hc with rfl | ⟨_, rfl⟩ | hc
    · simp only [invF]; rw [hz a (by simp) x]
    · exact hz _ (by simp) x
    · exact hz c (by simp [hc]) x
  · intro i j a b r cj ka kb ih hz
    apply ih
    intro c hc x
    simp only [List.mem_cons, mem_kept] at hc
    rcases hc with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hc
    · cases cj <;> simp only [meetF, joinF, ↓reduceIte, Bool.false_eq_true] <;>
        rw [hz a (by simp) x, hz b (by simp) x]
    · exact hz _ (by simp) x
    · exact hz _ (by simp) x
    · exact hz c (by simp [hc]) x

theorem coe_cons' {α : Type} (x : α) (l : List α) :
    ((x :: l : List α) : Multiset α) = (l : Multiset α) + {x} := by
  rw [add_comm, Multiset.singleton_add, Multiset.cons_coe]

theorem run_reach {n : ℕ} (y : BFn n) (R : ℕ → ℕ → ℕ → Multiset (BFn n) → Prop)
    (h1 : ∀ i j r (s : Multiset (BFn n)) (a : BFn n) (k : Bool), R i j r (s + {a}) →
      R i (j + 1) (r + (if k then 1 else 0))
        (s + (if k then ({a} : Multiset (BFn n)) else 0) + {fun x => !(a x)}))
    (h2 : ∀ i j r (s : Multiset (BFn n)) (a d : BFn n) (k l : Bool), R i j r (s + {a, d}) →
      R (i + 1) j (r + (if k then 1 else 0) + (if l then 1 else 0))
        (s + (if k then ({a} : Multiset (BFn n)) else 0) + (if l then ({d} : Multiset (BFn n)) else 0)
          + {fun x => a x && d x}) ∧
      R (i + 1) j (r + (if k then 1 else 0) + (if l then 1 else 0))
        (s + (if k then ({a} : Multiset (BFn n)) else 0) + (if l then ({d} : Multiset (BFn n)) else 0)
          + {fun x => a x || d x}))
    {b u : ℕ} {ws : List (BFn n)} (h : Run invF meetF joinF y b u ws) :
    ws.length ≤ b + 1 ∧ ∀ i j r, R i j r (ws : Multiset (BFn n)) →
      R (i + b) (j + u) (r + (b + 1 - ws.length)) {y} := by
  refine h (fun b u ws => ws.length ≤ b + 1 ∧ ∀ i j r, R i j r (ws : Multiset (BFn n)) →
      R (i + b) (j + u) (r + (b + 1 - ws.length)) {y}) ?_ ?_ ?_ ?_
  · exact ⟨by simp, fun i j r h => by simpa using h⟩
  · intro i j xs zs hp ⟨hl, ih⟩
    refine ⟨hp.length_eq ▸ hl, fun i0 j0 r hr => ?_⟩
    rw [← hp.length_eq]
    exact ih i0 j0 r (by rwa [Multiset.coe_eq_coe.2 hp])
  · intro i j a rest save ⟨hl, ih⟩
    cases save
    · simp only [kept, List.length_cons, ↓reduceIte, Bool.false_eq_true] at hl ih
      refine ⟨by simp; omega, fun i0 j0 r hr => ?_⟩
      have hs := h1 i0 j0 r (rest : Multiset (BFn n)) a false (by rw [← coe_cons']; exact hr)
      have := ih i0 (j0 + 1) _ (by rw [coe_cons']; simpa using hs)
      simp only [List.length_cons]
      have e1 : j0 + (j + 1) = j0 + 1 + j := by omega
      have e2 : r + (i + 1 - (rest.length + 1)) = r + 0 + (i + 1 - (rest.length + 1)) := by omega
      rw [e1, e2]; exact this
    · simp only [kept, List.length_cons, ↓reduceIte, Bool.false_eq_true] at hl ih
      refine ⟨by simp; omega, fun i0 j0 r hr => ?_⟩
      have hs := h1 i0 j0 r (rest : Multiset (BFn n)) a true (by rw [← coe_cons']; exact hr)
      have := ih i0 (j0 + 1) _ (by rw [coe_cons', coe_cons']; simpa using hs)
      simp only [List.length_cons]
      have e1 : j0 + (j + 1) = j0 + 1 + j := by omega
      have e2 : r + (i + 1 - (rest.length + 1)) = r + 1 + (i + 1 - (rest.length + 1 + 1)) := by
        omega
      rw [e1, e2]; exact this
  · intro i j a d rest cj ka kb ⟨hl, ih⟩
    have hin : ((a :: d :: rest : List (BFn n)) : Multiset (BFn n)) = (rest : Multiset (BFn n)) + {a, d} := by
      rw [coe_cons', coe_cons', Multiset.insert_eq_cons, ← Multiset.singleton_add]
      abel
    refine ⟨?_, fun i0 j0 r hr => ?_⟩
    · cases ka <;> cases kb <;> simp [kept] at hl ⊢ <;> omega
    · rw [hin] at hr
      have hs := h2 i0 j0 r _ a d ka kb hr
      have hs' : R (i0 + 1) j0 (r + (if ka then 1 else 0) + (if kb then 1 else 0))
          ((((if cj then meetF a d else joinF a d) :: kept ka a (kept kb d rest)) : List (BFn n)) :
            Multiset (BFn n)) := by
        cases cj
        · convert hs.2 using 1
          cases ka <;> cases kb <;> simp only [kept, coe_cons', ↓reduceIte,
            Bool.false_eq_true, add_zero] <;> abel
        · convert hs.1 using 1
          cases ka <;> cases kb <;> simp only [kept, coe_cons', ↓reduceIte,
            Bool.false_eq_true, add_zero] <;> abel
      have := ih _ _ _ hs'
      have e1 : i0 + (i + 1) = i0 + 1 + i := by omega
      have e2 : r + (i + 1 + 1 - (a :: d :: rest).length) = r + (if ka then 1 else 0) +
          (if kb then 1 else 0) + (i + 1 - ((if cj then meetF a d else joinF a d) ::
            kept ka a (kept kb d rest)).length) := by
        cases ka <;> cases kb <;> simp [kept] at hl ⊢ <;> omega
      rw [e1, e2]
      exact this

theorem filt_nb (gs : List Gate) (p : Gate → Bool) (hp : ∀ g, p g = true ↔ g.op ≠ GateOp.not) :
    (gs.filter p).length = nb gs := by
  unfold nb
  rw [List.countP_map, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro g _
  rw [hp g]
  rcases g with ⟨op, ins⟩
  cases op <;> simp

theorem filt_nu (gs : List Gate) (p : Gate → Bool) (hp : ∀ g, p g = true ↔ g.op = GateOp.not) :
    (gs.filter p).length = nu gs := by
  unfold nu
  rw [List.countP_map, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro g _
  rw [hp g]
  rcases g with ⟨op, ins⟩
  cases op <;> simp

theorem to_sched {n : ℕ} (hn : 0 < n) (f : BFn n)
    (hdep : ∀ i : Fin n, ∃ x : Fin n → Bool,
      f (Function.update x i false) ≠ f (Function.update x i true))
    (C : Circuit) (hfan : FanInTwo C) (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) :
    ∃ gs : List Gate, nb gs ≤ nb C.gates ∧ nu gs ≤ nu C.gates ∧ ∃ ws : List (BFn n),
      ws.Perm (List.ofFn fun i : Fin n => fun x : Fin n → Bool => x i) ∧
      Run invF meetF joinF f (nb gs) (nu gs) ws := by
  classical
  have hnc : ∃ y y' : Fin n → Bool, f y ≠ f y' := by
    obtain ⟨x, hx⟩ := hdep ⟨0, hn⟩
    exact ⟨_, _, hx⟩
  have hex : ∃ m, ∃ gs o, gs.length = m ∧ (gs.map Gate.op).Sublist (C.gates.map Gate.op) ∧
      SCleanL n gs ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
    obtain ⟨gs, o, hl, hcl, ho, hev⟩ := exists_sclean f hnc C hfan hev
    exact ⟨gs.length, gs, o, rfl, hl, hcl, ho, hev⟩
  obtain ⟨gs, o, hlen, hsub, hcl, ho, hev'⟩ := Nat.find_spec hex
  have hnd : ∀ p, p < gs.length → n + p = o ∨
      ∃ (q : ℕ) (g : Gate), gs[q]? = some g ∧ n + p ∈ g.inputs := by
    intro p hp
    by_contra! hbad
    obtain ⟨hne, hdead⟩ := hbad
    obtain ⟨gs', o', hsub', hlen', hcl', ho', hev''⟩ := erase_dead n gs o p hcl ho hp hne hdead
    have hlt : gs'.length < Nat.find hex := by omega
    exact Nat.find_min hex hlt ⟨gs', o', rfl, hsub'.trans hsub, hcl', ho',
      fun x => (hev'' x).trans (hev' x)⟩
  have hrun := run_live n gs o hcl ho hnd gs.length 0 (by omega)
  simp only [List.drop_zero] at hrun
  have hf : val gs n o = f := funext hev'
  rw [hf] at hrun
  refine ⟨gs, hsub.countP_le, hsub.countP_le, _, ?_, hrun⟩
  have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
      = (List.range n).map (val gs n) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      exact (val_input gs n ⟨i, by simpa using h1⟩).symm
  have hsl : ((liveList gs n o 0).map (val gs n)).Sublist
      (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) := by
    rw [e]; exact (List.filter_sublist).map _
  have hLnd : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).Nodup := by
    rw [List.nodup_ofFn]
    intro i j h
    have := congrFun h (fun k => decide (k = i))
    simp at this
    exact this.symm
  refine (List.perm_ext_iff_of_nodup (hLnd.sublist hsl) hLnd).2
    (fun a => ⟨fun ha => hsl.subset ha, fun ha => ?_⟩)
  rw [List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  by_contra hnot
  obtain ⟨x, hx⟩ := hdep i
  apply hx
  refine run_dep i hrun ?_ x
  intro a ha y
  have ha2 := hsl.subset ha
  rw [List.mem_ofFn] at ha2
  obtain ⟨j, rfl⟩ := ha2
  have hji : j ≠ i := by rintro rfl; exact hnot ha
  simp [Function.update_of_ne hji]

theorem val_snoc {n : ℕ} (G : List Gate) (g : Gate) (w : ℕ) (hw : w < n + G.length)
    (x : Fin n → Bool) : val (G ++ [g]) n w x = val G n w x := by
  unfold val
  rw [wiresFrom_append]
  exact getD_wiresFrom _ _ _ (by rw [length_wiresFrom]; simp; omega)

theorem new_wire {n : ℕ} (G : List Gate) (g : Gate) (hg : ∀ a ∈ g.inputs, a < n + G.length)
    (x : Fin n → Bool) :
    val (G ++ [g]) n (n + G.length) x = g.op.eval (g.inputs.map fun a => val G n a x) := by
  rw [val_gate n (G ++ [g]) G.length g (by simp) hg x]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact val_snoc G g a (hg a ha) x

def Inv (n : ℕ) (i j : ℕ) (s : Multiset (BFn n)) : Prop :=
  ∃ G : List Gate, (∀ g ∈ G, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
    g.inputs.length ≤ 2) ∧ nb G = i ∧ nu G = j ∧
    ∀ t ∈ s, ∃ w, w < n + G.length ∧ ∀ x, val G n w x = t x

theorem inv_add {n i j : ℕ} {s : Multiset (BFn n)} (G : List Gate)
    (hG : ∀ g ∈ G, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) (hs : ∀ t ∈ s, ∃ w, w < n + G.length ∧ ∀ x, val G n w x = t x)
    (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hl : g.inputs.length ≤ 2) (hg : ∀ a ∈ g.inputs, a < n + G.length)
    (t0 : BFn n) (ht0 : ∀ x, g.op.eval (g.inputs.map fun a => val G n a x) = t0 x)
    (hi : nb (G ++ [g]) = i) (hj : nu (G ++ [g]) = j) (s' : Multiset (BFn n))
    (hs' : ∀ t ∈ s', t ∈ s ∨ t = t0) : Inv n i j s' := by
  refine ⟨G ++ [g], ?_, hi, hj, ?_⟩
  · intro g' hg'
    rw [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with hg' | rfl
    · exact hG g' hg'
    · exact ⟨hop, hl⟩
  · intro t ht
    rcases hs' t ht with h | rfl
    · obtain ⟨w, hw, hv⟩ := hs t h
      exact ⟨w, by simp; omega, fun x => by rw [val_snoc G g w hw x]; exact hv x⟩
    · exact ⟨n + G.length, by simp, fun x => by rw [new_wire G g hg x]; exact ht0 x⟩

theorem to_circ {n : ℕ} (b u : ℕ) (f : BFn n)
    (hr : ∀ R : ℕ → ℕ → ℕ → Multiset (BFn n) → Prop,
      R 0 0 0 ((Finset.univ : Finset (Fin n)).val.map (fun i => fun x : Fin n → Bool => x i)) →
      (∀ i j r (s : Multiset (BFn n)) (a : BFn n) (k : Bool), R i j r (s + {a}) →
        R i (j + 1) (r + (if k then 1 else 0))
          (s + (if k then ({a} : Multiset (BFn n)) else 0) + {fun x => !(a x)})) →
      (∀ i j r (s : Multiset (BFn n)) (a d : BFn n) (k l : Bool), R i j r (s + {a, d}) →
        R (i + 1) j (r + (if k then 1 else 0) + (if l then 1 else 0))
          (s + (if k then ({a} : Multiset (BFn n)) else 0) +
            (if l then ({d} : Multiset (BFn n)) else 0) + {fun x => a x && d x}) ∧
        R (i + 1) j (r + (if k then 1 else 0) + (if l then 1 else 0))
          (s + (if k then ({a} : Multiset (BFn n)) else 0) +
            (if l then ({d} : Multiset (BFn n)) else 0) + {fun x => a x || d x})) →
      R b u (b + 1 - n) {f}) :
    Inv n b u {f} := by
  refine hr (fun i j _ s => Inv n i j s) ?_ ?_ ?_
  · refine ⟨[], by simp, rfl, rfl, fun t ht => ?_⟩
    rw [Multiset.mem_map] at ht
    obtain ⟨i, _, rfl⟩ := ht
    exact ⟨i, by simp, fun x => by rw [val_input]⟩
  · intro i j r s a k ⟨G, hG, hb, hu, hs⟩
    obtain ⟨wa, hwa, hva⟩ := hs a (by simp)
    refine inv_add G hG hs
      ⟨GateOp.not, [wa]⟩ (by simp) (by simp) (by simp [hwa]) (fun x => !(a x)) ?_
      (by rw [← hb]; simp [nb]) (by rw [← hu]; simp [nu]) _ ?_
    · intro x; simp [GateOp.eval, hva x]
    · intro t ht
      simp only [Multiset.mem_add, Multiset.mem_singleton] at ht
      rcases ht with (h | h) | h
      · exact Or.inl (Multiset.mem_add.2 (Or.inl h))
      · cases k
        · simp at h
        · simp at h
          subst h
          exact Or.inl (Multiset.mem_add.2 (Or.inr (Multiset.mem_singleton_self _)))
      · exact Or.inr h
  · intro i j r s a d k l ⟨G, hG, hb, hu, hs⟩
    obtain ⟨wa, hwa, hva⟩ := hs a (by simp)
    obtain ⟨wd, hwd, hvd⟩ := hs d (by simp)
    have hmem : ∀ t0 : BFn n, ∀ t ∈ s + (if k then ({a} : Multiset (BFn n)) else 0) +
        (if l then ({d} : Multiset (BFn n)) else 0) + {t0}, t ∈ s + {a, d} ∨ t = t0 := by
      intro t0 t ht
      simp only [Multiset.mem_add, Multiset.mem_singleton] at ht
      rcases ht with ((h | h) | h) | h
      · exact Or.inl (Multiset.mem_add.2 (Or.inl h))
      · cases k
        · simp at h
        · simp at h
          subst h
          exact Or.inl (by simp)
      · cases l
        · simp at h
        · simp at h
          subst h
          exact Or.inl (by simp)
      · exact Or.inr h
    constructor
    · refine inv_add G hG hs ⟨GateOp.and, [wa, wd]⟩ (by simp) (by simp) (by simp [hwa, hwd])
        (fun x => a x && d x)
        ?_ (by rw [← hb]; simp [nb]) (by rw [← hu]; simp [nu]) _ (hmem _)
      intro x; simp [GateOp.eval, hva x, hvd x]
    · refine inv_add G hG hs ⟨GateOp.or, [wa, wd]⟩ (by simp) (by simp) (by simp [hwa, hwd])
        (fun x => a x || d x)
        ?_ (by rw [← hb]; simp [nb]) (by rw [← hu]; simp [nu]) _ (hmem _)
      intro x; simp [GateOp.eval, hva x, hvd x]

end PEqualNP.Outside.L_lib_3393_aux

open PEqualNP.Outside.L_lib_3393_aux in

theorem PEqualNP.Outside.L_lib_3393 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let W := Fin n → Bool
  let T := W → Bool
  let start : Multiset T := (Finset.univ : Finset (Fin n)).val.map (fun i => fun x : W => x i)
  let keep := fun (k : Bool) (a : T) => if k then ({a} : Multiset T) else 0
  let cost := fun (k : Bool) => if k then (1 : Nat) else 0
  let reaches := fun (b u : Nat) (f : T) =>
    ∀ R : Nat → Nat → Nat → Multiset T → Prop,
      R 0 0 0 start →
      (∀ i j r (s : Multiset T) (a : T) (k : Bool), R i j r (s+{a}) →
        R i (j+1) (r+cost k) (s+keep k a+{fun x => !(a x)})) →
      (∀ i j r (s : Multiset T) (a d : T) (k l : Bool), R i j r (s+{a,d}) →
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x && d x}) ∧
        R (i+1) j (r+cost k+cost l) (s+keep k a+keep l d+{fun x => a x || d x})) →
      R b u (b+1-n) {f}
  ∀ (B U : Nat) (f : T),
    (∀ i : Fin n, ∃ x : W, f (Function.update x i false) ≠ f (Function.update x i true)) →
    ((∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      (C.gates.filter (fun g => g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ B ∧
      (C.gates.filter (fun g => g.op = PEqualNP.CircuitLowerBounds.GateOp.not)).length ≤ U ∧
      ∀ x : W, C.eval (List.ofFn x) = f x) ↔
      ∃ b ≤ B, ∃ u ≤ U, reaches b u f) := by
  intro n hn W T start keep cost reaches B U f hdep
  constructor
  · rintro ⟨C, hfan, hB, hU, hev⟩
    have hdep' : ∀ i : Fin n, ∃ x : Fin n → Bool,
        f (@Function.update _ _ (instDecidableEqFin n) x i false) ≠
          f (@Function.update _ _ (instDecidableEqFin n) x i true) := by
      intro i
      obtain ⟨x, hx⟩ := hdep i
      exact ⟨x, by convert hx⟩
    obtain ⟨gs, hb, hu, ws, hperm, hrun⟩ := to_sched hn f hdep' C hfan hev
    rw [filt_nb C.gates _ (fun g => by simp)] at hB
    rw [filt_nu C.gates _ (fun g => by simp)] at hU
    refine ⟨nb gs, le_trans hb hB, nu gs, le_trans hu hU, ?_⟩
    intro R h0 h1 h2
    have hws : (ws : Multiset (BFn n)) = start := by
      rw [Multiset.coe_eq_coe.2 hperm]
      show _ = Multiset.map _ (Finset.univ : Finset (Fin n)).val
      rw [Fin.univ_val_map]
    have h1' : ∀ i j r (s : Multiset (BFn n)) (a : BFn n) (k : Bool), R i j r (s + {a}) →
        R i (j + 1) (r + (if k then 1 else 0))
          (s + (if k then ({a} : Multiset (BFn n)) else 0) + {fun x => !(a x)}) := by
      intro i j r s a k h
      cases k
      · simpa [cost, keep] using h1 i j r s a false h
      · simpa [cost, keep] using h1 i j r s a true h
    have h2' : ∀ i j r (s : Multiset (BFn n)) (a d : BFn n) (k l : Bool), R i j r (s + {a, d}) →
        R (i + 1) j (r + (if k then 1 else 0) + (if l then 1 else 0))
          (s + (if k then ({a} : Multiset (BFn n)) else 0) +
            (if l then ({d} : Multiset (BFn n)) else 0) + {fun x => a x && d x}) ∧
        R (i + 1) j (r + (if k then 1 else 0) + (if l then 1 else 0))
          (s + (if k then ({a} : Multiset (BFn n)) else 0) +
            (if l then ({d} : Multiset (BFn n)) else 0) + {fun x => a x || d x}) := by
      intro i j r s a d k l h
      cases k <;> cases l
      · simpa [cost, keep] using h2 i j r s a d false false h
      · simpa [cost, keep] using h2 i j r s a d false true h
      · simpa [cost, keep] using h2 i j r s a d true false h
      · simpa [cost, keep] using h2 i j r s a d true true h
    have := (run_reach f R h1' h2' hrun).2 0 0 0 (by rw [hws]; exact h0)
    have hl : ws.length = n := by rw [hperm.length_eq]; simp
    simpa [hl] using this
  · rintro ⟨b, hb, u, hu, hr⟩
    obtain ⟨G, hG, hnb, hnu, hs⟩ := to_circ b u f (fun R h0 h1 h2 => by
      refine hr R h0 ?_ ?_
      · intro i j r s a k h
        cases k
        · simpa [cost, keep] using h1 i j r s a false h
        · simpa [cost, keep] using h1 i j r s a true h
      · intro i j r s a d k l h
        cases k <;> cases l
        · simpa [cost, keep] using h2 i j r s a d false false h
        · simpa [cost, keep] using h2 i j r s a d false true h
        · simpa [cost, keep] using h2 i j r s a d true false h
        · simpa [cost, keep] using h2 i j r s a d true true h)
    obtain ⟨w, _, hw⟩ := hs f (by simp)
    refine ⟨⟨G, w⟩, hG, ?_, ?_, fun x => hw x⟩
    · rw [filt_nb G _ (fun g => by simp)]; omega
    · rw [filt_nu G _ (fun g => by simp)]; omega
