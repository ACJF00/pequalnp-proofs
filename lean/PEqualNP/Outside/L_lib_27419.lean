import Mathlib.Data.Nat.Notation

namespace PEqualNP.Outside.L_lib_27419_aux

def upd (f : Nat → Fin 3) (v : Nat) (c : Fin 3) : Nat → Fin 3 :=
  fun i => if i = v then c else f i

def step (rec : (Nat → Fin 3) → Bool) (f : Nat → Fin 3) (v : Nat) (back : List Nat)
    (c : Fin 3) : Bool :=
  if back.all (fun u => f u != c) then rec (upd f v c) else true

def search : List (Nat × List Nat) → (Nat → Fin 3) → Bool
  | [], _ => false
  | (v, back) :: rest, f =>
    step (search rest) f v back 0 && step (search rest) f v back 1 &&
      step (search rest) f v back 2

def valid : List (Nat × List Nat) → List Nat → Bool
  | [], _ => true
  | (v, back) :: rest, done => back.all (fun u => done.contains u) && valid rest (v :: done)

def edgesOk (plan : List (Nat × List Nat)) (E : List (Nat × Nat)) : Bool :=
  plan.all (fun p => p.2.all (fun u => E.contains (p.1, u) || E.contains (u, p.1)))

theorem step_of (rec : (Nat → Fin 3) → Bool) (f : Nat → Fin 3) (v : Nat)
    (back : List Nat) (hs : step rec f v back 0 = true ∧ step rec f v back 1 = true ∧
      step rec f v back 2 = true) (c : Fin 3) : step rec f v back c = true := by
  obtain ⟨h0, h1, h2⟩ := hs
  match c with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

theorem sound (g : Nat → Fin 3) : ∀ (plan : List (Nat × List Nat)) (done : List Nat)
    (f : Nat → Fin 3), valid plan done = true → (∀ u ∈ done, f u = g u) →
    (∀ p ∈ plan, ∀ u ∈ p.2, g p.1 ≠ g u) → search plan f = true → False := by
  intro plan
  induction plan with
  | nil => intro done f _ _ _ h; simp [search] at h
  | cons p rest ih =>
    obtain ⟨v, back⟩ := p
    intro done f hv hf hg hs
    simp only [search, Bool.and_eq_true] at hs
    have hst := step_of (search rest) f v back ⟨hs.1.1, hs.1.2, hs.2⟩ (g v)
    simp only [valid, Bool.and_eq_true, List.all_eq_true] at hv
    have hb : back.all (fun u => f u != g v) = true := by
      rw [List.all_eq_true]
      intro u hu
      have hud : u ∈ done := by
        have := hv.1 u hu
        simpa using this
      have hne := hg (v, back) (List.mem_cons_self ..) u hu
      rw [hf u hud]
      simp only [bne_iff_ne, ne_eq]
      exact fun h => hne h.symm
    simp only [step, hb, if_true] at hst
    refine ih (v :: done) (upd f v (g v)) hv.2 ?_ ?_ hst
    · intro u hu
      simp only [upd]
      by_cases h : u = v
      · simp [h]
      · simp only [h, if_false]
        cases hu with
        | head => exact absurd rfl h
        | tail _ hu => exact hf u hu
    · intro q hq
      exact hg q (List.mem_cons_of_mem _ hq)

theorem edges_sound (plan : List (Nat × List Nat)) (E : List (Nat × Nat))
    (h : edgesOk plan E = true) (g : Nat → Fin 3) (hg : ∀ e ∈ E, g e.1 ≠ g e.2) :
    ∀ p ∈ plan, ∀ u ∈ p.2, g p.1 ≠ g u := by
  intro p hp u hu
  simp only [edgesOk, List.all_eq_true, Bool.or_eq_true] at h
  rcases h p hp u hu with h1 | h1
  · exact hg _ (by simpa using h1)
  · intro he
    exact hg _ (by simpa using h1) he.symm

theorem search_cons (v : Nat) (back : List Nat) (rest : List (Nat × List Nat))
    (f : Nat → Fin 3)
    (h0 : back.all (fun u => f u != 0) = true → search rest (upd f v 0) = true)
    (h1 : back.all (fun u => f u != 1) = true → search rest (upd f v 1) = true)
    (h2 : back.all (fun u => f u != 2) = true → search rest (upd f v 2) = true) :
    search ((v, back) :: rest) f = true := by
  simp only [search, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold step; split
    · exact h0 ‹_›
    · rfl
  · unfold step; split
    · exact h1 ‹_›
    · rfl
  · unfold step; split
    · exact h2 ‹_›
    · rfl

def p35 : List (Nat × List Nat) := []

def p34 : List (Nat × List Nat) := (34, [0, 11, 15]) :: p35

def p33 : List (Nat × List Nat) := (15, [5, 25]) :: p34

def p32 : List (Nat × List Nat) := (5, [1, 11]) :: p33

def p31 : List (Nat × List Nat) := (25, [0, 1]) :: p32

def p30 : List (Nat × List Nat) := (7, [20, 22, 30]) :: p31

def p29 : List (Nat × List Nat) := (33, [12, 22, 24]) :: p30

def p28 : List (Nat × List Nat) := (10, [21, 22, 30]) :: p29

def p27 : List (Nat × List Nat) := (22, [2, 23]) :: p28

def p26 : List (Nat × List Nat) := (23, [20, 24]) :: p27

def p25 : List (Nat × List Nat) := (2, [12, 21]) :: p26

def p24 : List (Nat × List Nat) := (30, [3, 17]) :: p25

def p23 : List (Nat × List Nat) := (24, [4, 19]) :: p24

def p22 : List (Nat × List Nat) := (20, [17, 19]) :: p23

def p21 : List (Nat × List Nat) := (17, [8, 28]) :: p22

def p20 : List (Nat × List Nat) := (12, [4, 32]) :: p21

def p19 : List (Nat × List Nat) := (19, [28, 29]) :: p20

def p18 : List (Nat × List Nat) := (28, [6, 13]) :: p19

def p17 : List (Nat × List Nat) := (1, [9, 26]) :: p18

def p16 : List (Nat × List Nat) := (11, [16, 26]) :: p17

def p15 : List (Nat × List Nat) := (4, [27, 29]) :: p16

def p14 : List (Nat × List Nat) := (26, [9, 31]) :: p15

def p13 : List (Nat × List Nat) := (29, [13, 18]) :: p14

def p12 : List (Nat × List Nat) := (13, [14, 16]) :: p13

def p11 : List (Nat × List Nat) := (8, [3, 6, 16]) :: p12

def p10 : List (Nat × List Nat) := (3, [21, 31]) :: p11

def p9 : List (Nat × List Nat) := (6, [14, 18]) :: p10

def p8 : List (Nat × List Nat) := (14, [27, 31]) :: p9

def p7 : List (Nat × List Nat) := (31, [32]) :: p8

def p6 : List (Nat × List Nat) := (0, [9, 16]) :: p7

def p5 : List (Nat × List Nat) := (9, [16]) :: p6

def p4 : List (Nat × List Nat) := (16, [18]) :: p5

def p3 : List (Nat × List Nat) := (18, [27]) :: p4

def p2 : List (Nat × List Nat) := (27, [32]) :: p3

def p1 : List (Nat × List Nat) := (32, [21]) :: p2

def p0 : List (Nat × List Nat) := (21, []) :: p1

theorem leaf0 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 0) 32 1) 27 0) 18 1) 16 0) = true := by decide +kernel

theorem leaf1 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 0) 32 1) 27 0) 18 1) 16 2) = true := by decide +kernel

theorem leaf2 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 0) 32 1) 27 0) 18 2) 16 0) = true := by decide +kernel

theorem leaf3 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 0) 32 1) 27 0) 18 2) 16 1) = true := by decide +kernel

theorem leaf4 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 0) 32 1) 27 2) 18 0) = true := by decide +kernel

theorem leaf5 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 0) 32 1) 27 2) 18 1) = true := by decide +kernel

theorem leaf6 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 0) 32 2) 27 0) 18 1) 16 0) = true := by decide +kernel

theorem leaf7 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 0) 32 2) 27 0) 18 1) 16 2) = true := by decide +kernel

theorem leaf8 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 0) 32 2) 27 0) 18 2) 16 0) = true := by decide +kernel

theorem leaf9 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 0) 32 2) 27 0) 18 2) 16 1) = true := by decide +kernel

theorem leaf10 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 0) 32 2) 27 1) 18 0) = true := by decide +kernel

theorem leaf11 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 0) 32 2) 27 1) 18 2) = true := by decide +kernel

theorem leaf12 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 1) 32 0) 27 1) 18 0) 16 1) = true := by decide +kernel

theorem leaf13 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 1) 32 0) 27 1) 18 0) 16 2) = true := by decide +kernel

theorem leaf14 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 1) 32 0) 27 1) 18 2) 16 0) = true := by decide +kernel

theorem leaf15 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 1) 32 0) 27 1) 18 2) 16 1) = true := by decide +kernel

theorem leaf16 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 1) 32 0) 27 2) 18 0) = true := by decide +kernel

theorem leaf17 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 1) 32 0) 27 2) 18 1) = true := by decide +kernel

theorem leaf18 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 1) 32 2) 27 0) 18 1) = true := by decide +kernel

theorem leaf19 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 1) 32 2) 27 0) 18 2) = true := by decide +kernel

theorem leaf20 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 1) 32 2) 27 1) 18 0) 16 1) = true := by decide +kernel

theorem leaf21 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 1) 32 2) 27 1) 18 0) 16 2) = true := by decide +kernel

theorem leaf22 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 1) 32 2) 27 1) 18 2) 16 0) = true := by decide +kernel

theorem leaf23 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 1) 32 2) 27 1) 18 2) 16 1) = true := by decide +kernel

theorem leaf24 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 2) 32 0) 27 1) 18 0) = true := by decide +kernel

theorem leaf25 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 2) 32 0) 27 1) 18 2) = true := by decide +kernel

theorem leaf26 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 2) 32 0) 27 2) 18 0) 16 1) = true := by decide +kernel

theorem leaf27 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 2) 32 0) 27 2) 18 0) 16 2) = true := by decide +kernel

theorem leaf28 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 2) 32 0) 27 2) 18 1) 16 0) = true := by decide +kernel

theorem leaf29 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 2) 32 0) 27 2) 18 1) 16 2) = true := by decide +kernel

theorem leaf30 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 2) 32 1) 27 0) 18 1) = true := by decide +kernel

theorem leaf31 : search p4 (upd (upd (upd (upd (fun _ => 0) 21 2) 32 1) 27 0) 18 2) = true := by decide +kernel

theorem leaf32 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 2) 32 1) 27 2) 18 0) 16 1) = true := by decide +kernel

theorem leaf33 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 2) 32 1) 27 2) 18 0) 16 2) = true := by decide +kernel

theorem leaf34 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 2) 32 1) 27 2) 18 1) 16 0) = true := by decide +kernel

theorem leaf35 : search p5 (upd (upd (upd (upd (upd (fun _ => 0) 21 2) 32 1) 27 2) 18 1) 16 2) = true := by decide +kernel

theorem plan_search : search p0 (fun _ => 0) = true :=
  (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => leaf0) (fun h => absurd h (by decide)) (fun _ => leaf1))) (fun _ => (search_cons _ _ _ _ (fun _ => leaf2) (fun _ => leaf3) (fun h => absurd h (by decide)))))) (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => leaf4) (fun _ => leaf5) (fun h => absurd h (by decide)))))) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => leaf6) (fun h => absurd h (by decide)) (fun _ => leaf7))) (fun _ => (search_cons _ _ _ _ (fun _ => leaf8) (fun _ => leaf9) (fun h => absurd h (by decide)))))) (fun _ => (search_cons _ _ _ _ (fun _ => leaf10) (fun h => absurd h (by decide)) (fun _ => leaf11))) (fun h => absurd h (by decide)))))) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => leaf12) (fun _ => leaf13))) (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => leaf14) (fun _ => leaf15) (fun h => absurd h (by decide)))))) (fun _ => (search_cons _ _ _ _ (fun _ => leaf16) (fun _ => leaf17) (fun h => absurd h (by decide)))))) (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => leaf18) (fun _ => leaf19))) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => leaf20) (fun _ => leaf21))) (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => leaf22) (fun _ => leaf23) (fun h => absurd h (by decide)))))) (fun h => absurd h (by decide)))))) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => leaf24) (fun h => absurd h (by decide)) (fun _ => leaf25))) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => leaf26) (fun _ => leaf27))) (fun _ => (search_cons _ _ _ _ (fun _ => leaf28) (fun h => absurd h (by decide)) (fun _ => leaf29))) (fun h => absurd h (by decide)))))) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => leaf30) (fun _ => leaf31))) (fun h => absurd h (by decide)) (fun _ => (search_cons _ _ _ _ (fun _ => (search_cons _ _ _ _ (fun h => absurd h (by decide)) (fun _ => leaf32) (fun _ => leaf33))) (fun _ => (search_cons _ _ _ _ (fun _ => leaf34) (fun h => absurd h (by decide)) (fun _ => leaf35))) (fun h => absurd h (by decide)))))) (fun h => absurd h (by decide)))))

def edges : List (Nat × Nat) := [(0, 9), (0, 16), (0, 25), (0, 34), (1, 5), (1, 9), (1, 25), (1, 26), (2, 12), (2, 21), (2, 22), (3, 8), (3, 21), (3, 30), (3, 31), (4, 12), (4, 24), (4, 27), (4, 29), (5, 11), (5, 15), (6, 8), (6, 14), (6, 18), (6, 28), (7, 20), (7, 22), (7, 30), (8, 16), (8, 17), (9, 16), (9, 26), (10, 21), (10, 22), (10, 30), (11, 16), (11, 26), (11, 34), (12, 32), (12, 33), (13, 14), (13, 16), (13, 28), (13, 29), (14, 27), (14, 31), (15, 25), (15, 34), (16, 18), (17, 20), (17, 28), (17, 30), (18, 27), (18, 29), (19, 20), (19, 24), (19, 28), (19, 29), (20, 23), (21, 32), (22, 23), (22, 33), (23, 24), (24, 33), (26, 31), (27, 32), (31, 32)]

theorem plan_valid : valid p0 [] = true := by decide

theorem plan_edges : edgesOk p0 edges = true := by decide

end PEqualNP.Outside.L_lib_27419_aux

open PEqualNP.Outside.L_lib_27419_aux in
theorem PEqualNP.Outside.L_lib_27419 : ∀ (E : List (ℕ × ℕ)),
  E = [(0, 9), (0, 16), (0, 25), (0, 34), (1, 5), (1, 9), (1, 25), (1, 26), (2, 12), (2, 21), (2, 22), (3, 8), (3, 21), (3, 30), (3, 31), (4, 12), (4, 24), (4, 27), (4, 29), (5, 11), (5, 15), (6, 8), (6, 14), (6, 18), (6, 28), (7, 20), (7, 22), (7, 30), (8, 16), (8, 17), (9, 16), (9, 26), (10, 21), (10, 22), (10, 30), (11, 16), (11, 26), (11, 34), (12, 32), (12, 33), (13, 14), (13, 16), (13, 28), (13, 29), (14, 27), (14, 31), (15, 25), (15, 34), (16, 18), (17, 20), (17, 28), (17, 30), (18, 27), (18, 29), (19, 20), (19, 24), (19, 28), (19, 29), (20, 23), (21, 32), (22, 23), (22, 33), (23, 24), (24, 33), (26, 31), (27, 32), (31, 32)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE ⟨col, hcol⟩
  subst hE
  exact sound col p0 [] (fun _ => 0) plan_valid (by simp)
    (edges_sound p0 edges plan_edges col hcol) plan_search
