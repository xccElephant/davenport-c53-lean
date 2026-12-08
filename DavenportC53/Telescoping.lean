import Mathlib
import DavenportC53.Defs
import DavenportC53.GroupRingOlson
import DavenportC53.FreezeSchmid
import DavenportC53.SmallPrimes

open scoped BigOperators

/-!
# Global Telescoping Theorem and Complete 7-Case Proof of `C53` Upper Bounds

This module proves:
1. `telescoping_invariant`, `single_stage_bound`, `two_stage_bound`: the 1-line telescoping
   invariant `D(C_m^3) ≤ α * m - C` iterated over arbitrary composite multipliers `M ≥ 1`.
2. `normalizedDavenport_le_of_A5` and `C53_le_of_A5`: complete 7-case proof over ALL `n ≥ 2`,
   yielding `Constant53.C53 ≤ max (233 / 71) ((94 + A5) / 34)` for any `A5 ≤ 22` with
   `∀ k ≥ 13, D_k(C_5^3) ≤ 5 * k + A5`.
3. Immediate corollaries:
   - `C53_ge_three`: `3 ≤ Constant53.C53`
   - `C53_le_115_div_34`: `Constant53.C53 ≤ 115 / 34` (100% pure algebraic, 0 finite searches)
   - `C53_le_58_div_17`: `Constant53.C53 ≤ 58 / 17` (Phase-1 zero-external)
   - `C53_le_56_div_17_of_eta53`: `η(C_5^3) ≤ 53 → Constant53.C53 ≤ 56 / 17`
   - `C53_le_233_div_71_of_eta33`: `η(C_5^3) ≤ 33 → Constant53.C53 ≤ 233 / 71`
   - `C53_le_471_div_142_of_eta33`: `η(C_5^3) ≤ 33 → Constant53.C53 ≤ 471 / 142`
-/

namespace DavenportC53

section TelescopingHelpers

/-- Total-function wrapper for `D(C_n^3)` avoiding `[NeZero n]` transport issues. -/
noncomputable def dav3 (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else
    letI : NeZero n := ⟨h⟩
    Constant53.davenportConstant (Fin 3 → ZMod n)

lemma dav3_eq (n : ℕ) [NeZero n] :
    dav3 n = Constant53.davenportConstant (Fin 3 → ZMod n) := by
  unfold dav3
  rw [dif_neg (NeZero.ne n)]

lemma dav3_eq_prime_pow (p a : ℕ) [Fact p.Prime] :
    dav3 (p ^ a) = 3 * p ^ a - 2 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
  rw [dav3_eq]
  exact davenportConstant_prime_pow p a

lemma dav3_ge {n : ℕ} (hn : 1 ≤ n) : 3 * n - 2 ≤ dav3 n := by
  have : NeZero n := ⟨by omega⟩
  rw [dav3_eq]
  exact davenportConstant_ge_three_mul_sub_two n

/-- Single prime peeling step: if `D_k(C_r^3) ≤ r * k + A` for `k ≥ kmin`, and `3 * m - 2 ≥ kmin`,
then `dav3 (r * m) ≤ r * dav3 m + A`. -/
lemma dav3_mul_le_of_linear {r m A kmin : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hguard : kmin ≤ 3 * m - 2)
    (hlin : letI : NeZero r := ⟨by omega⟩; ∀ k, kmin ≤ k → kDavenport k (Fin 3 → ZMod r) ≤ r * k + A) :
    dav3 (r * m) ≤ r * dav3 m + A := by
  have : NeZero r := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : NeZero (r * m) := ⟨mul_ne_zero (by omega) (by omega)⟩
  rw [dav3_eq (r * m), dav3_eq m]
  have h1 := davenportConstant_mul_le r m
  have h2 : kmin ≤ Constant53.davenportConstant (Fin 3 → ZMod m) :=
    hguard.trans (davenportConstant_ge_three_mul_sub_two m)
  exact h1.trans (hlin _ h2)

/-- The 1-line telescoping invariant in `ℝ`:
if `dav3 m ≤ α * m - C` and for every prime `r ∣ M` we have
`dav3 (r * m') ≤ r * dav3 m' + C * (r - 1)` for all `m' ≥ m`,
then `dav3 (m * M) ≤ α * (m * M) - C`. -/
lemma telescoping_invariant {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) (α C : ℝ)
    (hbase : (dav3 m : ℝ) ≤ α * (m : ℝ) - C)
    (hstep : ∀ r : ℕ, r.Prime → r ∣ M → ∀ m' : ℕ, m ≤ m' →
      (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + C * ((r : ℝ) - 1)) :
    (dav3 (m * M) : ℝ) ≤ α * ((m * M : ℕ) : ℝ) - C := by
  induction M using Nat.strong_induction_on generalizing m with
  | h M ih =>
    by_cases hM1 : M = 1
    · subst hM1; simpa using hbase
    · obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hM1
      rcases hr_dvd with ⟨M', hM_eq⟩
      have hM'_pos : 1 ≤ M' := by
        by_contra h0; push Not at h0
        have : M' = 0 := by omega
        rw [this, mul_zero] at hM_eq; omega
      have hM'_lt : M' < M := by have := hr_prime.two_le; nlinarith
      have hstep_r := hstep r hr_prime ⟨M', hM_eq⟩ m le_rfl
      have hrm_pos : 1 ≤ r * m := by have := hr_prime.two_le; nlinarith
      have hrm_base : (dav3 (r * m) : ℝ) ≤ α * ((r * m : ℕ) : ℝ) - C := by
        have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        calc (dav3 (r * m) : ℝ)
            ≤ (r : ℝ) * (dav3 m : ℝ) + C * ((r : ℝ) - 1) := hstep_r
          _ ≤ (r : ℝ) * (α * (m : ℝ) - C) + C * ((r : ℝ) - 1) := by nlinarith
          _ = α * ((r * m : ℕ) : ℝ) - C := by push_cast; ring
      have hrec := ih M' hM'_lt hrm_pos hM'_pos hrm_base (fun q hq hqM' m' hm' => by
        have hqM : q ∣ M := by rw [hM_eq]; exact dvd_mul_of_dvd_right hqM' r
        have hle_m : m ≤ m' := le_trans (by have := hr_prime.two_le; nlinarith) hm'
        exact hstep q hq hqM m' hle_m)
      have heq_mul : r * m * M' = m * M := by rw [hM_eq]; ring
      rwa [heq_mul] at hrec

/-- Converting `dav3 n ≤ α * n - C` into `normalizedDavenport n hn ≤ α` (when `α ≤ C + 1`). -/
lemma normalizedDavenport_le_of_linear {n : ℕ} (hn : 2 ≤ n) {α C : ℝ}
    (hD : (dav3 n : ℝ) ≤ α * (n : ℝ) - C) (hαC : α ≤ C + 1) :
    Constant53.normalizedDavenport n hn ≤ α := by
  unfold Constant53.normalizedDavenport
  have : NeZero n := ⟨by omega⟩
  rw [← dav3_eq n]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hn1]
  linarith

/-- Single-stage telescoping from a prime power `Q = p ^ a ≥ 2`. -/
lemma single_stage_bound {p a M : ℕ} [Fact p.Prime] (ha : 1 ≤ a) (hM : 1 ≤ M) {C : ℝ} (hC : 2 ≤ C)
    (hstep : ∀ r : ℕ, r.Prime → r ∣ M → ∀ m' : ℕ, p ^ a ≤ m' →
      (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + C * ((r : ℝ) - 1)) :
    ∀ hn : 2 ≤ p ^ a * M, Constant53.normalizedDavenport (p ^ a * M) hn ≤ 3 + (C - 2) / ((p ^ a : ℕ) : ℝ) := by
  intro hn
  have hQ2 : 2 ≤ p ^ a := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hQpos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ a)
  let α : ℝ := 3 + (C - 2) / ((p ^ a : ℕ) : ℝ)
  have hbase : (dav3 (p ^ a) : ℝ) ≤ α * ((p ^ a : ℕ) : ℝ) - C := by
    rw [dav3_eq_prime_pow p a]
    have hsub : ((3 * p ^ a - 2 : ℕ) : ℝ) = 3 * ((p ^ a : ℕ) : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 3 * p ^ a)]; push_cast; ring
    rw [hsub]
    dsimp [α]
    have hmul : (3 + (C - 2) / ((p ^ a : ℕ) : ℝ)) * ((p ^ a : ℕ) : ℝ) - C =
        3 * ((p ^ a : ℕ) : ℝ) - 2 := by
      field_simp; ring
    linarith
  have htel := telescoping_invariant (m := p ^ a) (M := M) (by omega) hM α C hbase hstep
  have hαC : α ≤ C + 1 := by
    dsimp [α]
    have hQ1 : (1 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p ^ a)
    have hdiv : (C - 2) / ((p ^ a : ℕ) : ℝ) ≤ C - 2 := div_le_self (by linarith) hQ1
    linarith
  exact normalizedDavenport_le_of_linear hn htel hαC

/-- Two-stage telescoping from a prime power `Q = p ^ a ≥ 2`:
peel `M ≥ 2` with constant `C₁ ≥ 2`, then peel `R ≥ 1` with constant `C₂ ≥ C₁`. -/
lemma two_stage_bound {p a M R : ℕ} [Fact p.Prime] (ha : 1 ≤ a) (hM : 2 ≤ M) (hR : 1 ≤ R)
    {C₁ C₂ : ℝ} (hC₁ : 2 ≤ C₁) (hC₁₂ : C₁ ≤ C₂)
    (hstep₁ : ∀ r : ℕ, r.Prime → r ∣ M → ∀ m' : ℕ, p ^ a ≤ m' →
      (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + C₁ * ((r : ℝ) - 1))
    (hstep₂ : ∀ r : ℕ, r.Prime → r ∣ R → ∀ m' : ℕ, p ^ a * M ≤ m' →
      (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + C₂ * ((r : ℝ) - 1)) :
    ∀ hn : 2 ≤ p ^ a * M * R,
      Constant53.normalizedDavenport (p ^ a * M * R) hn ≤
        3 + (C₁ - 2 + (C₂ - C₁) / 2) / ((p ^ a : ℕ) : ℝ) := by
  intro hn
  have hQ2 : 2 ≤ p ^ a := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hQpos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ a)
  let α₁ : ℝ := 3 + (C₁ - 2) / ((p ^ a : ℕ) : ℝ)
  have hbase₁ : (dav3 (p ^ a) : ℝ) ≤ α₁ * ((p ^ a : ℕ) : ℝ) - C₁ := by
    rw [dav3_eq_prime_pow p a]
    have hsub : ((3 * p ^ a - 2 : ℕ) : ℝ) = 3 * ((p ^ a : ℕ) : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 3 * p ^ a)]; push_cast; ring
    rw [hsub]
    dsimp [α₁]
    have hmul : (3 + (C₁ - 2) / ((p ^ a : ℕ) : ℝ)) * ((p ^ a : ℕ) : ℝ) - C₁ =
        3 * ((p ^ a : ℕ) : ℝ) - 2 := by
      field_simp; ring
    linarith
  have hstage1 := telescoping_invariant (m := p ^ a) (M := M) (by omega) (by omega) α₁ C₁ hbase₁ hstep₁
  let α₂ : ℝ := 3 + (C₁ - 2 + (C₂ - C₁) / 2) / ((p ^ a : ℕ) : ℝ)
  have hbase₂ : (dav3 (p ^ a * M) : ℝ) ≤ α₂ * ((p ^ a * M : ℕ) : ℝ) - C₂ := by
    have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hdiff : α₂ * ((p ^ a * M : ℕ) : ℝ) - C₂ - (α₁ * ((p ^ a * M : ℕ) : ℝ) - C₁) =
        (C₂ - C₁) * ((M : ℝ) / 2 - 1) := by
      dsimp [α₁, α₂]
      rw [Nat.cast_mul]
      field_simp
      ring
    have hnn : (0 : ℝ) ≤ (C₂ - C₁) * ((M : ℝ) / 2 - 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hstage2 := telescoping_invariant (m := p ^ a * M) (M := R) (by nlinarith) hR α₂ C₂ hbase₂ hstep₂
  have hα₂C₂ : α₂ ≤ C₂ + 1 := by
    dsimp [α₂]
    have hQ1 : (1 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p ^ a)
    have hnum : C₁ - 2 + (C₂ - C₁) / 2 ≤ C₂ - 2 := by linarith
    have hnum_nn : 0 ≤ C₁ - 2 + (C₂ - C₁) / 2 := by linarith
    have hdiv : (C₁ - 2 + (C₂ - C₁) / 2) / ((p ^ a : ℕ) : ℝ) ≤ C₁ - 2 + (C₂ - C₁) / 2 :=
      div_le_self hnum_nn hQ1
    linarith
  exact normalizedDavenport_le_of_linear hn hstage2 hα₂C₂

end TelescopingHelpers

section LocalStepPackage

lemma peel_step_two (m' : ℕ) (hm' : 2 ≤ m') :
    (dav3 (2 * m') : ℝ) ≤ 2 * (dav3 m' : ℝ) + 3 * ((2 : ℝ) - 1) := by
  have h := dav3_mul_le_of_linear (r := 2) (m := m') (A := 3) (kmin := 2) (by omega) (by omega)
    (by omega) kDavenport_two_linear
  have hr : ((dav3 (2 * m') : ℕ) : ℝ) ≤ ((2 * dav3 m' + 3 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr; linarith

lemma peel_step_three (m' : ℕ) (hm' : 2 ≤ m') :
    (dav3 (3 * m') : ℝ) ≤ 3 * (dav3 m' : ℝ) + 3 * ((3 : ℝ) - 1) := by
  have h := dav3_mul_le_of_linear (r := 3) (m := m') (A := 6) (kmin := 3) (by omega) (by omega)
    (by omega) kDavenport_three_linear
  have hr : ((dav3 (3 * m') : ℕ) : ℝ) ≤ ((3 * dav3 m' + 6 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr; linarith

lemma peel_step_five {A5 : ℕ} (h5 : ∀ k, 13 ≤ k → kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + A5)
    (m' : ℕ) (hm' : 5 ≤ m') :
    (dav3 (5 * m') : ℝ) ≤ 5 * (dav3 m' : ℝ) + ((A5 : ℝ) / 4) * ((5 : ℝ) - 1) := by
  have h := dav3_mul_le_of_linear (r := 5) (m := m') (A := A5) (kmin := 13) (by omega) (by omega)
    (by omega) h5
  have hr : ((dav3 (5 * m') : ℕ) : ℝ) ≤ ((5 * dav3 m' + A5 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr; linarith

lemma peel_step_seven (m' : ℕ) (hm' : 5 ≤ m') :
    (dav3 (7 * m') : ℝ) ≤ 7 * (dav3 m' : ℝ) + (11 / 2 : ℝ) * ((7 : ℝ) - 1) := by
  have h := dav3_mul_le_of_linear (r := 7) (m := m') (A := 33) (kmin := 9) (by omega) (by omega)
    (by omega) kDavenport_seven_linear
  have hr : ((dav3 (7 * m') : ℕ) : ℝ) ≤ ((7 * dav3 m' + 33 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr; linarith

lemma peel_step_eleven (m' : ℕ) (hm' : 5 ≤ m') :
    (dav3 (11 * m') : ℝ) ≤ 11 * (dav3 m' : ℝ) + 6 * ((11 : ℝ) - 1) := by
  have h := dav3_mul_le_of_linear (r := 11) (m := m') (A := 60) (kmin := 10) (by omega) (by omega)
    (by omega) kDavenport_eleven_linear
  have hr : ((dav3 (11 * m') : ℕ) : ℝ) ≤ ((11 * dav3 m' + 60 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr; linarith

lemma peel_step_thirteen (m' : ℕ) (hm' : 5 ≤ m') :
    (dav3 (13 * m') : ℝ) ≤ 13 * (dav3 m' : ℝ) + (73 / 12 : ℝ) * ((13 : ℝ) - 1) := by
  have h := dav3_mul_le_of_linear (r := 13) (m := m') (A := 73) (kmin := 11) (by omega) (by omega)
    (by omega) kDavenport_thirteen_linear
  have hr : ((dav3 (13 * m') : ℕ) : ℝ) ≤ ((13 * dav3 m' + 73 : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr; linarith

/-- Universal peeling step with `C = 355 / 54` for ANY prime `r` and `m' ≥ 5` (given `A5 ≤ 22`). -/
lemma peel_step_universal {A5 : ℕ} (hA5 : A5 ≤ 22)
    (h5 : ∀ k, 13 ≤ k → kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + A5)
    (r : ℕ) (hr : r.Prime) (m' : ℕ) (hm' : 5 ≤ m') :
    (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + (355 / 54 : ℝ) * ((r : ℝ) - 1) := by
  by_cases h2 : r = 2
  · subst h2; linarith [peel_step_two m' (by omega)]
  · by_cases h3 : r = 3
    · subst h3; linarith [peel_step_three m' (by omega)]
    · by_cases h5' : r = 5
      · subst h5'
        have hA5r : (A5 : ℝ) ≤ 22 := by exact_mod_cast hA5
        linarith [peel_step_five h5 m' hm']
      · have hr7 : 7 ≤ r := by
          have := hr.two_le
          have h4 : r ≠ 4 := fun h => by rw [h] at hr; exact absurd hr (by decide)
          have h6 : r ≠ 6 := fun h => by rw [h] at hr; exact absurd hr (by decide)
          omega
        have : Fact r.Prime := ⟨hr⟩
        have h := dav3_mul_le_of_linear (r := r) (m := m') (A := (355 * r - 507) / 54) (kmin := 12)
          (by omega) (by omega) (by omega) (kDavenport_universal_phase2 r hr7)
        have hr_cast : ((dav3 (r * m') : ℕ) : ℝ) ≤ ((r * dav3 m' + (355 * r - 507) / 54 : ℕ) : ℝ) := by
          exact_mod_cast h
        have hdiv_le : (((355 * r - 507) / 54 : ℕ) : ℝ) ≤ (355 / 54 : ℝ) * ((r : ℝ) - 1) := by
          have h1 : 54 * ((355 * r - 507) / 54) ≤ 355 * r - 507 := Nat.mul_div_le _ 54
          have h2 : 355 * r - 507 ≤ 355 * (r - 1) := by omega
          have h3 : 54 * ((355 * r - 507) / 54) ≤ 355 * (r - 1) := h1.trans h2
          have h3r : (54 : ℝ) * (((355 * r - 507) / 54 : ℕ) : ℝ) ≤ 355 * ((r - 1 : ℕ) : ℝ) := by
            exact_mod_cast h3
          have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
          rw [hr1] at h3r
          linarith
        push_cast at hr_cast
        linarith

/-- Helper: splitting off the exact power of a prime `q` from a positive integer `N`. -/
lemma split_prime_power (q N : ℕ) (hq : q.Prime) (hN : 1 ≤ N) :
    ∃ c M : ℕ, 1 ≤ M ∧ N = q ^ c * M ∧ ¬ q ∣ M ∧ ∀ r : ℕ, r.Prime → r ∣ M → r ∣ N ∧ r ≠ q := by
  let c := N.factorization q
  have hdvd : q ^ c ∣ N := Nat.ordProj_dvd N q
  rcases hdvd with ⟨M, hM⟩
  have hMpos : 1 ≤ M := by
    by_contra h0; push Not at h0
    have : M = 0 := by omega
    rw [this, mul_zero] at hM; omega
  have hnotdvd : ¬ q ∣ M := by
    intro hqM
    have hpow : q ^ (c + 1) ∣ N := by
      rw [hM, pow_succ]
      rcases hqM with ⟨k, rfl⟩
      exact ⟨k, by ring⟩
    have hle := (hq.pow_dvd_iff_le_factorization (by omega : N ≠ 0)).mp hpow
    dsimp [c] at hle
    omega
  refine ⟨c, M, hMpos, hM, hnotdvd, fun r hr hrM => ⟨?_, fun heq => hnotdvd (heq ▸ hrM)⟩⟩
  rw [hM]; exact dvd_mul_of_dvd_right hrM _

lemma prime_le_16_cases {p : ℕ} (hp : p.Prime) (hle : p ≤ 16) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have := hp.two_le
  interval_cases p
  · left; rfl
  · right; left; rfl
  · exact absurd hp (by decide)
  · right; right; left; rfl
  · exact absurd hp (by decide)
  · right; right; right; left; rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · right; right; right; right; left; rfl
  · exact absurd hp (by decide)
  · right; right; right; right; right; rfl
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

end LocalStepPackage

section GlobalBounds

/-- **Main Parametric Pointwise Theorem**:
For ANY `A5 ≤ 22` such that `∀ k ≥ 13, D_k(C_5^3) ≤ 5 * k + A5`, every integer `n ≥ 2` satisfies
`normalizedDavenport n hn ≤ max (233 / 71) ((94 + A5) / 34)`. -/
theorem normalizedDavenport_le_of_A5 (A5 : ℕ) (hA5 : A5 ≤ 22)
    (h5 : ∀ k, 13 ≤ k → kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + A5)
    (n : ℕ) (hn : 2 ≤ n) :
    Constant53.normalizedDavenport n hn ≤ max (233 / 71 : ℝ) ((94 + (A5 : ℝ)) / 34) := by
  set B : ℝ := max (233 / 71 : ℝ) ((94 + (A5 : ℝ)) / 34)
  have hB1 : (233 / 71 : ℝ) ≤ B := le_max_left _ _
  have hB2 : (94 + (A5 : ℝ)) / 34 ≤ B := le_max_right _ _
  have hA5r : (A5 : ℝ) ≤ 22 := by exact_mod_cast hA5
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  generalize hp_def : n.primeFactors.max' hpf_ne = p
  have hp_mem : p ∈ n.primeFactors := hp_def ▸ Finset.max'_mem _ hpf_ne
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨a, R, hRpos, hn_eq, hnotpR, hRprimes⟩ := split_prime_power p n hp_prime (by omega)
  have ha1 : 1 ≤ a := by
    by_contra ha0; push Not at ha0
    have : a = 0 := by omega
    rw [this, pow_zero, one_mul] at hn_eq
    exact hnotpR (hn_eq ▸ hp_dvd)
  have hRlt : ∀ r : ℕ, r.Prime → r ∣ R → r < p := by
    intro r hr hrR
    obtain ⟨hrn, hrne⟩ := hRprimes r hr hrR
    have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, by omega⟩
    have hle : r ≤ p := hp_def ▸ Finset.le_max' n.primeFactors r hrmem
    omega
  have hcast_nd : ∀ {m : ℕ} (hm : 2 ≤ m), m = n →
      Constant53.normalizedDavenport m hm = Constant53.normalizedDavenport n hn := by
    intro m hm heq; subst heq; rfl
  -- CASE 1: Q = p ^ a ≥ 17
  by_cases hQ17 : 17 ≤ p ^ a
  · have hbound := single_stage_bound (p := p) (a := a) (M := R) ha1 hRpos
      (C := 355 / 54) (by norm_num)
      (fun r hr _ m' hm' => peel_step_universal hA5 h5 r hr m' (by omega))
      (hn_eq ▸ hn)
    rw [hcast_nd (hn_eq ▸ hn) hn_eq.symm] at hbound
    have hQ17r : (17 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by exact_mod_cast hQ17
    have hdiv : ((355 / 54 : ℝ) - 2) / ((p ^ a : ℕ) : ℝ) ≤ ((355 / 54 : ℝ) - 2) / 17 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ17r
    linarith
  push Not at hQ17
  have hp_le16 : p ≤ 16 := by
    have : p ≤ p ^ a := calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right hp_prime.pos ha1
    omega
  rcases prime_le_16_cases hp_prime hp_le16 with rfl | rfl | rfl | rfl | rfl | rfl
  · -- CASE 2: p = 2 ⇒ n = 2 ^ a
    have hR1 : R = 1 := by
      by_contra hRne
      obtain ⟨r, hr, hrR⟩ := Nat.exists_prime_and_dvd hRne
      have := hRlt r hr hrR; have := hr.two_le; omega
    rw [hR1, mul_one] at hn_eq
    have hD : dav3 n = 3 * n - 2 := by rw [hn_eq]; exact dav3_eq_prime_pow 2 a
    have hnd : Constant53.normalizedDavenport n hn ≤ 3 := by
      apply normalizedDavenport_le_of_linear hn (C := 2) _ (by norm_num)
      rw [hD]
      have hsub : ((3 * n - 2 : ℕ) : ℝ) = 3 * (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 3 * n)]; push_cast; ring
      linarith
    linarith
  · -- CASE 3: p = 3 ⇒ n = 3 ^ a * 2 ^ b
    have hR_only2 : ∀ r : ℕ, r.Prime → r ∣ R → r = 2 := fun r hr hrR => by
      have := hRlt r hr hrR; have := hr.two_le; omega
    by_cases ha2 : 2 ≤ a
    · have hQ9 : 9 ≤ 3 ^ a := calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha2
      have hbound := single_stage_bound (p := 3) (a := a) (M := R) ha1 hRpos (C := 3) (by norm_num)
        (fun r hr hrR m' hm' => by
          have hr2 : r = 2 := hR_only2 r hr hrR
          subst hr2; exact peel_step_two m' (by omega))
        (hn_eq ▸ hn)
      rw [hcast_nd (hn_eq ▸ hn) hn_eq.symm] at hbound
      have hQ9r : (9 : ℝ) ≤ ((3 ^ a : ℕ) : ℝ) := by exact_mod_cast hQ9
      have hdiv : ((3 : ℝ) - 2) / ((3 ^ a : ℕ) : ℝ) ≤ ((3 : ℝ) - 2) / 9 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ9r
      linarith
    · have ha_eq : a = 1 := by omega
      rw [ha_eq, pow_one] at hn_eq
      obtain ⟨b, R', hR'pos, hR_eq, _, hR'p⟩ := split_prime_power 2 R Nat.prime_two hRpos
      have hR'1 : R' = 1 := by
        by_contra hne
        obtain ⟨r, hr, hrR'⟩ := Nat.exists_prime_and_dvd hne
        exact (hR'p r hr hrR').2 (hR_only2 r hr (hR'p r hr hrR').1)
      rw [hR'1, mul_one] at hR_eq
      rw [hR_eq] at hn_eq
      by_cases hb0 : b = 0
      · rw [hb0, pow_zero, mul_one] at hn_eq
        subst hn_eq
        have hD : dav3 3 = 7 := by have := dav3_eq_prime_pow 3 1; simpa using this
        unfold Constant53.normalizedDavenport
        rw [← dav3_eq 3, hD]; norm_num; linarith
      · by_cases hb1 : b = 1
        · have hn6 : n = 6 := by rw [hn_eq, hb1]; norm_num
          subst hn6
          have h6 := peel_step_two 3 (by omega)
          have h3 : dav3 3 = 7 := by have := dav3_eq_prime_pow 3 1; simpa using this
          rw [h3] at h6
          unfold Constant53.normalizedDavenport
          rw [← dav3_eq 6]
          have h6' : (dav3 6 : ℝ) ≤ 17 := by
            norm_num at h6
            exact_mod_cast h6
          norm_num
          linarith
        · have hb2 : 2 ≤ b := by omega
          have h2b4 : 4 ≤ 2 ^ b := calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb2
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have hstep := peel_step_three (2 ^ b) (by omega)
          have hbase : dav3 (2 ^ b) = 3 * 2 ^ b - 2 := dav3_eq_prime_pow 2 b
          have hn_ge12 : 12 ≤ n := by omega
          have hDn : (dav3 n : ℝ) ≤ 3 * (n : ℝ) := by
            rw [hn_eq]
            have hsub : ((3 * 2 ^ b - 2 : ℕ) : ℝ) = 3 * ((2 ^ b : ℕ) : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ 3 * 2 ^ b)]; push_cast; ring
            rw [hbase, hsub] at hstep
            rw [Nat.cast_mul]; push_cast at hstep ⊢; linarith
          unfold Constant53.normalizedDavenport
          have : NeZero n := ⟨by omega⟩
          rw [← dav3_eq n]
          have hn12r : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge12
          have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          rw [div_le_iff₀ hn1]
          nlinarith
  · -- CASE 4: p = 5, Q = 5
    have ha_eq : a = 1 := by
      by_contra hne; have ha2 : 2 ≤ a := by omega
      have : 25 ≤ 5 ^ a := calc 25 = 5 ^ 2 := by norm_num
        _ ≤ 5 ^ a := Nat.pow_le_pow_right (by omega) ha2
      omega
    rw [ha_eq] at hn_eq
    have hbound := single_stage_bound (p := 5) (a := 1) (M := R) le_rfl hRpos (C := 3) (by norm_num)
      (fun r hr hrR m' hm' => by
        have hrlt := hRlt r hr hrR
        have : r = 2 ∨ r = 3 := by
          have := hr.two_le
          interval_cases r
          · left; rfl
          · right; rfl
          · exact absurd hr (by decide)
        rcases this with rfl | rfl
        · exact peel_step_two m' (by omega)
        · exact peel_step_three m' (by omega))
      (hn_eq ▸ hn)
    rw [hcast_nd (hn_eq ▸ hn) hn_eq.symm] at hbound
    norm_num at hbound; linarith
  · -- CASE 5: p = 7, Q = 7
    have ha_eq : a = 1 := by
      by_contra hne; have ha2 : 2 ≤ a := by omega
      have : 49 ≤ 7 ^ a := calc 49 = 7 ^ 2 := by norm_num
        _ ≤ 7 ^ a := Nat.pow_le_pow_right (by omega) ha2
      omega
    rw [ha_eq, pow_one] at hn_eq
    obtain ⟨c, M, hMpos, hR_eq, _, hMp⟩ := split_prime_power 5 R Nat.prime_five hRpos
    have hM23 : ∀ r : ℕ, r.Prime → r ∣ M → r = 2 ∨ r = 3 := fun r hr hrM => by
      have hrR := (hMp r hr hrM).1
      have hrne := (hMp r hr hrM).2
      have hrlt := hRlt r hr hrR
      have := hr.two_le
      interval_cases r
      · left; rfl
      · right; rfl
      · exact absurd hr (by decide)
      · exact absurd rfl hrne
      · exact absurd hr (by decide)
    by_cases hc0 : c = 0
    · rw [hc0, pow_zero, one_mul] at hR_eq
      have hbound := single_stage_bound (p := 7) (a := 1) (M := M) le_rfl hMpos (C := 3) (by norm_num)
        (fun r hr hrM m' hm' => by
          rcases hM23 r hr hrM with rfl | rfl
          · exact peel_step_two m' (by omega)
          · exact peel_step_three m' (by omega))
        (by rw [pow_one, ← hR_eq, ← hn_eq]; exact hn)
      rw [hcast_nd _ (by rw [pow_one, ← hR_eq, ← hn_eq])] at hbound
      norm_num at hbound; linarith
    · by_cases hM1 : M = 1
      · rw [hM1, mul_one] at hR_eq
        by_cases hc1 : c = 1
        · have hn35 : n = 35 := by rw [hn_eq, hR_eq, hc1]; norm_num
          subst hn35
          have hstep := peel_step_five h5 7 (by omega)
          have h7 : dav3 7 = 19 := by have := dav3_eq_prime_pow 7 1; simpa using this
          rw [h7] at hstep
          unfold Constant53.normalizedDavenport
          rw [← dav3_eq 35]
          have h35 : (dav3 35 : ℝ) ≤ 95 + (A5 : ℝ) := by
            have : (dav3 (5 * 7) : ℝ) = (dav3 35 : ℝ) := rfl
            linarith
          linarith
        · have hc2 : 2 ≤ c := by omega
          have h5c25 : 25 ≤ 5 ^ c := calc 25 = 5 ^ 2 := by norm_num
            _ ≤ 5 ^ c := Nat.pow_le_pow_right (by omega) hc2
          have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
          have hstep := peel_step_seven (5 ^ c) (by omega)
          have hbase : dav3 (5 ^ c) = 3 * 5 ^ c - 2 := dav3_eq_prime_pow 5 c
          have hn_ge175 : 175 ≤ n := by rw [hn_eq, hR_eq]; nlinarith
          have hDn : (dav3 n : ℝ) ≤ 3 * (n : ℝ) + 19 := by
            rw [hn_eq, hR_eq]
            have hsub : ((3 * 5 ^ c - 2 : ℕ) : ℝ) = 3 * ((5 ^ c : ℕ) : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ 3 * 5 ^ c)]; push_cast; ring
            rw [hbase, hsub] at hstep
            rw [Nat.cast_mul]; push_cast at hstep ⊢; linarith
          unfold Constant53.normalizedDavenport
          have : NeZero n := ⟨by omega⟩
          rw [← dav3_eq n]
          have hn175r : (175 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge175
          have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          rw [div_le_iff₀ hn1]
          nlinarith
      · have hM2 : 2 ≤ M := by omega
        set C₂ : ℝ := max 3 ((A5 : ℝ) / 4)
        have hbound := two_stage_bound (p := 7) (a := 1) (M := M) (R := 5 ^ c)
          le_rfl hM2 (Nat.one_le_pow c 5 (by omega)) (C₁ := 3) (C₂ := C₂) (by norm_num) (le_max_left _ _)
          (fun r hr hrM m' hm' => by
            rcases hM23 r hr hrM with rfl | rfl
            · exact peel_step_two m' (by omega)
            · exact peel_step_three m' (by omega))
          (fun r hr hr5c m' hm' => by
            have hr5 : r = 5 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp (hr.dvd_of_dvd_pow hr5c)
            subst hr5
            have hle : (A5 : ℝ) / 4 ≤ C₂ := le_max_right _ _
            have hp5 := peel_step_five h5 m' (by omega)
            push_cast; linarith)
          (by rw [pow_one]; have : 7 * M * 5 ^ c = n := by rw [hn_eq, hR_eq]; ring
              rw [this]; exact hn)
        have heq_n : 7 ^ 1 * M * 5 ^ c = n := by rw [pow_one, hn_eq, hR_eq]; ring
        rw [hcast_nd _ heq_n] at hbound
        have hC₂_bound : 3 + (3 - 2 + (C₂ - 3) / 2) / ((7 ^ 1 : ℕ) : ℝ) ≤ B := by
          by_cases h12 : (A5 : ℝ) ≤ 12
          · have hC₂eq : C₂ = 3 := max_eq_left (by linarith)
            rw [hC₂eq]; norm_num; linarith
          · have hC₂eq : C₂ = (A5 : ℝ) / 4 := max_eq_right (by linarith)
            rw [hC₂eq]; push_cast
            by_cases h15 : (A5 : ℝ) ≤ 15 <;> linarith
        linarith
  · -- CASE 6: p = 11, Q = 11
    have ha_eq : a = 1 := by
      by_contra hne; have ha2 : 2 ≤ a := by omega
      have : 121 ≤ 11 ^ a := calc 121 = 11 ^ 2 := by norm_num
        _ ≤ 11 ^ a := Nat.pow_le_pow_right (by omega) ha2
      omega
    rw [ha_eq, pow_one] at hn_eq
    obtain ⟨c, M, hMpos, hR_eq, _, hMp⟩ := split_prime_power 7 R Nat.prime_seven hRpos
    have hM235 : ∀ r : ℕ, r.Prime → r ∣ M → r = 2 ∨ r = 3 ∨ r = 5 := fun r hr hrM => by
      have hrR := (hMp r hr hrM).1
      have hrne := (hMp r hr hrM).2
      have hrlt := hRlt r hr hrR
      have := hr.two_le
      interval_cases r
      · left; rfl
      · right; left; rfl
      · exact absurd hr (by decide)
      · right; right; rfl
      · exact absurd hr (by decide)
      · exact absurd rfl hrne
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
    set C_le5 : ℝ := max 3 ((A5 : ℝ) / 4)
    have hstep_M : ∀ r : ℕ, r.Prime → r ∣ M → ∀ m' : ℕ, 11 ^ 1 ≤ m' →
        (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + C_le5 * ((r : ℝ) - 1) := by
      intro r hr hrM m' hm'
      have h3le : (3 : ℝ) ≤ C_le5 := le_max_left _ _
      have h5le : (A5 : ℝ) / 4 ≤ C_le5 := le_max_right _ _
      rcases hM235 r hr hrM with rfl | rfl | rfl
      · push_cast; linarith [peel_step_two m' (by omega)]
      · push_cast; linarith [peel_step_three m' (by omega)]
      · push_cast; linarith [peel_step_five h5 m' (by omega)]
    by_cases hc0 : c = 0
    · rw [hc0, pow_zero, one_mul] at hR_eq
      have hbound := single_stage_bound (p := 11) (a := 1) (M := M) le_rfl hMpos
        (C := C_le5) (le_trans (by norm_num) (le_max_left _ _)) hstep_M
        (by rw [pow_one, ← hR_eq, ← hn_eq]; exact hn)
      rw [hcast_nd _ (by rw [pow_one, ← hR_eq, ← hn_eq])] at hbound
      have hC_bound : 3 + (C_le5 - 2) / ((11 ^ 1 : ℕ) : ℝ) ≤ B := by
        by_cases h12 : (A5 : ℝ) ≤ 12
        · have : C_le5 = 3 := max_eq_left (by linarith)
          rw [this]; norm_num; linarith
        · have : C_le5 = (A5 : ℝ) / 4 := max_eq_right (by linarith)
          rw [this]; push_cast; linarith
      linarith
    · by_cases hc2 : 2 ≤ c
      · have h7c49 : 49 ≤ 7 ^ c := calc 49 = 7 ^ 2 := by norm_num
          _ ≤ 7 ^ c := Nat.pow_le_pow_right (by omega) hc2
        have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
        have hbound := single_stage_bound (p := 7) (a := c) (M := 11 * M) (by omega) (by omega)
          (C := 6) (by norm_num)
          (fun r hr hr11M m' hm' => by
            rcases hr.dvd_mul.mp hr11M with hr11 | hrM
            · have hr_eq : r = 11 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hr11
              subst hr_eq; exact peel_step_eleven m' (by omega)
            · rcases hM235 r hr hrM with rfl | rfl | rfl
              · push_cast; linarith [peel_step_two m' (by omega)]
              · push_cast; linarith [peel_step_three m' (by omega)]
              · push_cast; linarith [peel_step_five h5 m' (by omega)])
          (by have : 7 ^ c * (11 * M) = n := by rw [hn_eq, hR_eq]; ring
              rw [this]; exact hn)
        rw [hcast_nd _ (by rw [hn_eq, hR_eq]; ring)] at hbound
        have h49r : (49 : ℝ) ≤ ((7 ^ c : ℕ) : ℝ) := by exact_mod_cast h7c49
        have hdiv : ((6 : ℝ) - 2) / ((7 ^ c : ℕ) : ℝ) ≤ ((6 : ℝ) - 2) / 49 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) h49r
        linarith
      · have hc1 : c = 1 := by omega
        rw [hc1, pow_one] at hR_eq
        by_cases hM1 : M = 1
        · have hn77 : n = 77 := by rw [hn_eq, hR_eq, hM1]
          subst hn77
          have hstep := peel_step_seven 11 (by omega)
          have h11 : dav3 11 = 31 := by
            have : Fact (Nat.Prime 11) := ⟨by decide⟩
            have h := dav3_eq_prime_pow 11 1; norm_num at h; exact h
          rw [h11] at hstep
          unfold Constant53.normalizedDavenport
          rw [← dav3_eq 77]
          have h77 : (dav3 77 : ℝ) ≤ 250 := by
            norm_num at hstep
            exact_mod_cast hstep
          norm_num; linarith
        · have hM2 : 2 ≤ M := by omega
          have hbound := two_stage_bound (p := 11) (a := 1) (M := M) (R := 7)
            le_rfl hM2 (by omega) (C₁ := C_le5) (C₂ := 11 / 2)
            (le_trans (by norm_num) (le_max_left _ _))
            (max_le (by norm_num) (by linarith))
            hstep_M
            (fun r hr hr7 m' hm' => by
              have hr_eq : r = 7 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_seven).mp hr7
              subst hr_eq; exact peel_step_seven m' (by omega))
            (by rw [pow_one]; have : 11 * M * 7 = n := by rw [hn_eq, hR_eq]; ring
                rw [this]; exact hn)
          rw [hcast_nd _ (by rw [pow_one, hn_eq, hR_eq]; ring)] at hbound
          have hC_bound : 3 + (C_le5 - 2 + ((11 / 2 : ℝ) - C_le5) / 2) / ((11 ^ 1 : ℕ) : ℝ) ≤ B := by
            by_cases h12 : (A5 : ℝ) ≤ 12
            · have : C_le5 = 3 := max_eq_left (by linarith)
              rw [this]; norm_num; linarith
            · have : C_le5 = (A5 : ℝ) / 4 := max_eq_right (by linarith)
              rw [this]; push_cast
              by_cases h18 : (A5 : ℝ) ≤ 18 <;> linarith
          linarith
  · -- CASE 7: p = 13, Q = 13
    have ha_eq : a = 1 := by
      by_contra hne; have ha2 : 2 ≤ a := by omega
      have : 169 ≤ 13 ^ a := calc 169 = 13 ^ 2 := by norm_num
        _ ≤ 13 ^ a := Nat.pow_le_pow_right (by omega) ha2
      omega
    rw [ha_eq, pow_one] at hn_eq
    obtain ⟨c, M, hMpos, hR_eq, _, hMp⟩ := split_prime_power 11 R (by decide) hRpos
    have hM2357 : ∀ r : ℕ, r.Prime → r ∣ M → r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 := fun r hr hrM => by
      have hrR := (hMp r hr hrM).1
      have hrne := (hMp r hr hrM).2
      have hrlt := hRlt r hr hrR
      have := hr.two_le
      interval_cases r
      · left; rfl
      · right; left; rfl
      · exact absurd hr (by decide)
      · right; right; left; rfl
      · exact absurd hr (by decide)
      · right; right; right; rfl
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
      · exact absurd rfl hrne
      · exact absurd hr (by decide)
    have hstep_M : ∀ r : ℕ, r.Prime → r ∣ M → ∀ m' : ℕ, 13 ^ 1 ≤ m' →
        (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + (11 / 2 : ℝ) * ((r : ℝ) - 1) := by
      intro r hr hrM m' hm'
      rcases hM2357 r hr hrM with rfl | rfl | rfl | rfl
      · linarith [peel_step_two m' (by omega)]
      · linarith [peel_step_three m' (by omega)]
      · linarith [peel_step_five h5 m' (by omega)]
      · exact peel_step_seven m' (by omega)
    by_cases hc0 : c = 0
    · rw [hc0, pow_zero, one_mul] at hR_eq
      have hbound := single_stage_bound (p := 13) (a := 1) (M := M) le_rfl hMpos
        (C := 11 / 2) (by norm_num) hstep_M (by rw [pow_one, ← hR_eq, ← hn_eq]; exact hn)
      rw [hcast_nd _ (by rw [pow_one, ← hR_eq, ← hn_eq])] at hbound
      norm_num at hbound; linarith
    · by_cases hc2 : 2 ≤ c
      · have h11c121 : 121 ≤ 11 ^ c := calc 121 = 11 ^ 2 := by norm_num
          _ ≤ 11 ^ c := Nat.pow_le_pow_right (by omega) hc2
        have : Fact (Nat.Prime 11) := ⟨by decide⟩
        have hbound := single_stage_bound (p := 11) (a := c) (M := 13 * M) (by omega) (by omega)
          (C := 73 / 12) (by norm_num)
          (fun r hr hr13M m' hm' => by
            rcases hr.dvd_mul.mp hr13M with hr13 | hrM
            · have hr_eq : r = 13 := (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp hr13
              subst hr_eq; exact peel_step_thirteen m' (by omega)
            · rcases hM2357 r hr hrM with rfl | rfl | rfl | rfl
              · linarith [peel_step_two m' (by omega)]
              · linarith [peel_step_three m' (by omega)]
              · linarith [peel_step_five h5 m' (by omega)]
              · linarith [peel_step_seven m' (by omega)])
          (by have : 11 ^ c * (13 * M) = n := by rw [hn_eq, hR_eq]; ring
              rw [this]; exact hn)
        rw [hcast_nd _ (by rw [hn_eq, hR_eq]; ring)] at hbound
        have h121r : (121 : ℝ) ≤ ((11 ^ c : ℕ) : ℝ) := by exact_mod_cast h11c121
        have hdiv : ((73 / 12 : ℝ) - 2) / ((11 ^ c : ℕ) : ℝ) ≤ ((73 / 12 : ℝ) - 2) / 121 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) h121r
        linarith
      · have hc1 : c = 1 := by omega
        rw [hc1, pow_one] at hR_eq
        by_cases hM1 : M = 1
        · have hn143 : n = 143 := by rw [hn_eq, hR_eq, hM1]
          subst hn143
          have hstep := peel_step_eleven 13 (by omega)
          have h13 : dav3 13 = 37 := by
            have : Fact (Nat.Prime 13) := ⟨by decide⟩
            have h := dav3_eq_prime_pow 13 1; norm_num at h; exact h
          rw [h13] at hstep
          unfold Constant53.normalizedDavenport
          rw [← dav3_eq 143]
          have h143 : (dav3 143 : ℝ) ≤ 467 := by
            norm_num at hstep
            exact_mod_cast hstep
          norm_num; linarith
        · have hM2 : 2 ≤ M := by omega
          have hbase13 : (dav3 13 : ℝ) ≤ (85 / 26 : ℝ) * (13 : ℝ) - (11 / 2 : ℝ) := by
            have : Fact (Nat.Prime 13) := ⟨by decide⟩
            have h13 : dav3 13 = 37 := by have h := dav3_eq_prime_pow 13 1; norm_num at h; exact h
            rw [h13]; norm_num
          have h13M := telescoping_invariant (m := 13) (M := M) (by omega) (by omega) (85 / 26) (11 / 2)
            hbase13 (fun r hr hrM m' hm' => hstep_M r hr hrM m' (by omega))
          have hpeel11 := peel_step_eleven (13 * M) (by omega)
          have h143M : (dav3 n : ℝ) ≤ (935 / 2 : ℝ) * (M : ℝ) - 1 / 2 := by
            have heq : n = 11 * (13 * M) := by rw [hn_eq, hR_eq]; ring
            rw [heq]
            push_cast at h13M
            linarith
          unfold Constant53.normalizedDavenport
          have : NeZero n := ⟨by omega⟩
          rw [← dav3_eq n]
          have hn_eq_143M : n = 143 * M := by rw [hn_eq, hR_eq]; ring
          have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
          rw [div_le_iff₀ hn1]
          have hnr : (n : ℝ) = 143 * (M : ℝ) := by exact_mod_cast hn_eq_143M
          have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
          rw [hnr]
          nlinarith

/-- **Main Parametric Supremum Theorem**:
For ANY `A5 ≤ 22` such that `∀ k ≥ 13, D_k(C_5^3) ≤ 5 * k + A5`,
`Constant53.C53 ≤ max (233 / 71) ((94 + A5) / 34)`. -/
theorem C53_le_of_A5 (A5 : ℕ) (hA5 : A5 ≤ 22)
    (h5 : ∀ k, 13 ≤ k → kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + A5) :
    Constant53.C53 ≤ max (233 / 71 : ℝ) ((94 + (A5 : ℝ)) / 34) := by
  unfold Constant53.C53
  apply csSup_le
  · exact ⟨Constant53.normalizedDavenport 2 le_rfl, 2, le_rfl, rfl⟩
  · rintro r ⟨n, hn, rfl⟩
    exact normalizedDavenport_le_of_A5 A5 hA5 h5 n hn

/-- **Lower Bound**: `3 ≤ Constant53.C53`. -/
theorem C53_ge_three : (3 : ℝ) ≤ Constant53.C53 := by
  have hbdd : BddAbove {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n), r = Constant53.normalizedDavenport n hn} := by
    refine ⟨max (233 / 71 : ℝ) ((94 + (21 : ℝ)) / 34), ?_⟩
    rintro r ⟨n, hn, rfl⟩
    exact normalizedDavenport_le_of_A5 21 (by omega)
      (fun k hk => kDavenport_five_pure_phase2 k (by omega)) n hn
  have hmem : Constant53.normalizedDavenport 2 le_rfl ∈
      {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n), r = Constant53.normalizedDavenport n hn} :=
    ⟨2, le_rfl, rfl⟩
  have h2 : (3 : ℝ) ≤ Constant53.normalizedDavenport 2 le_rfl := by
    unfold Constant53.normalizedDavenport
    have hge := davenportConstant_ge_three_mul_sub_two 2
    have hge_r : (4 : ℝ) ≤ (Constant53.davenportConstant (Fin 3 → ZMod 2) : ℝ) := by exact_mod_cast hge
    norm_num; linarith
  exact h2.trans (le_csSup hbdd hmem)

/-- **Pure Algebraic Zero-External Bound (Phase 2, 0 papers, 0 finite searches)**:
`Constant53.C53 ≤ 115 / 34`. -/
theorem C53_le_115_div_34 : Constant53.C53 ≤ 115 / 34 := by
  have h := C53_le_of_A5 21 (by omega) (fun k hk => kDavenport_five_pure_phase2 k (by omega))
  norm_num at h
  exact h

/-- **Phase-1 Zero-External Bound**: `Constant53.C53 ≤ 58 / 17`. -/
theorem C53_le_58_div_17 : Constant53.C53 ≤ 58 / 17 :=
  C53_le_115_div_34.trans (by norm_num)

/-- **Parametric Bound from `η(C_5^3) ≤ 53`**: `Constant53.C53 ≤ 56 / 17`. -/
theorem C53_le_56_div_17_of_eta53 (hη53 : etaConstant 5 (Fin 3 → ZMod 5) ≤ 53) :
    Constant53.C53 ≤ 56 / 17 := by
  have h := C53_le_of_A5 18 (by omega) (fun k hk => kDavenport_five_of_eta53 hη53 k (by omega))
  norm_num at h
  exact h

/-- **Parametric Main Bound from `η(C_5^3) ≤ 33`**: `Constant53.C53 ≤ 233 / 71`. -/
theorem C53_le_233_div_71_of_eta33 (hη33 : etaConstant 5 (Fin 3 → ZMod 5) ≤ 33) :
    Constant53.C53 ≤ 233 / 71 := by
  have h := C53_le_of_A5 12 (by omega) (fun k hk => kDavenport_five_of_eta33 hη33 k (by omega))
  norm_num at h
  exact h

/-- **Phase-1 Parametric Bound from `η(C_5^3) ≤ 33`**: `Constant53.C53 ≤ 471 / 142`. -/
theorem C53_le_471_div_142_of_eta33 (hη33 : etaConstant 5 (Fin 3 → ZMod 5) ≤ 33) :
    Constant53.C53 ≤ 471 / 142 :=
  (C53_le_233_div_71_of_eta33 hη33).trans (by norm_num)

end GlobalBounds

end DavenportC53
