import Mathlib
import DavenportC53.Defs
import DavenportC53.GroupRingOlson

open scoped BigOperators

/-!
# Self-Contained Proof of `η(C_5^3) ≤ 53` (Lemma 8)

This module proves `etaConstant 5 (Fin 3 → ZMod 5) ≤ 53` completely from scratch with zero external
axioms and zero `native_decide` (using only pure kernel `decide` on two tiny finite checks):
1. `hasBoundedZeroSum_five_sq` / `etaConstant_five_sq_le`: `η(C_5^2) ≤ 13` (5-line proof from
   Olson's `D(C_5^3) = 13` and `D(C_5^2) ≤ 9`).
2. `f5_1_at_most_five_lines`: Any sequence over `𝔽_5^2 \ {0}` with no short zero-sum of length `≤ 5`
   occupies at most 5 of the 6 one-dimensional lines (GL₂(𝔽₅)-reduced to 256 tuples via pure `decide`).
   Corollary `f5_2_le_10`: `m ≤ 2 → |S| ≤ 10`.
3. `f5_3_le_11`: Any short-zero-free sequence in `𝔽_5^2` with `≤ 3` terms per line has length `≤ 11`
   (GL₂(𝔽₅)-reduced to 3 base pairs `B+B`, `A+B`, `A+A` and 920 non-constant 4-tuples checked against
   exact 5-entry cost tables via pure kernel `decide`).
4. `etaConstant_five_cube_le_53`: plane averaging over `{w ≠ 0 : w · v₀ = 0}` in `𝔽_5^3`, giving
   `212 ≤ 124` (`m = 1`), `204 ≤ 192` (`m = 2`), `200 ≤ 192` (`m = 3`), `196 ≤ 192` (`m = 4`).
-/

namespace DavenportC53

section FiniteChecksF5Sq

/-- Fast Boolean check: does a 6-element list over `ℕ × ℕ` have a nonempty sublist of
length `≤ 5` summing to `(0, 0) (mod 5)`? -/
def hasShortZS6Bool (v0 v1 v2 v3 v4 v5 : ℕ × ℕ) : Bool :=
  (List.range 63).any fun mask' =>
    let mask := mask' + 1
    let b0 := (mask &&& 1) != 0
    let b1 := (mask &&& 2) != 0
    let b2 := (mask &&& 4) != 0
    let b3 := (mask &&& 8) != 0
    let b4 := (mask &&& 16) != 0
    let b5 := (mask &&& 32) != 0
    let cnt := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
               (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)
    let sx := (if b0 then v0.1 else 0) + (if b1 then v1.1 else 0) + (if b2 then v2.1 else 0) +
              (if b3 then v3.1 else 0) + (if b4 then v4.1 else 0) + (if b5 then v5.1 else 0)
    let sy := (if b0 then v0.2 else 0) + (if b1 then v1.2 else 0) + (if b2 then v2.2 else 0) +
              (if b3 then v3.2 else 0) + (if b4 then v4.2 else 0) + (if b5 then v5.2 else 0)
    decide (cnt ≤ 5 ∧ sx % 5 = 0 ∧ sy % 5 = 0)

/-- All `4^4 = 256` normalized 6-tuples `{(1,0), (0,1), c₁(1,1), c₂(1,2), c₃(1,3), c₄(1,4)}`
have a nonempty zero-sum of length `≤ 5` (pure kernel `decide`). -/
lemma f5_1_bool_check :
    (List.range 4).all (fun a1 =>
      let c1 := a1 + 1
      (List.range 4).all (fun a2 =>
        let c2 := a2 + 1
        (List.range 4).all (fun a3 =>
          let c3 := a3 + 1
          (List.range 4).all (fun a4 =>
            let c4 := a4 + 1
            hasShortZS6Bool (1, 0) (0, 1) (c1, c1) (c2, (2 * c2) % 5) (c3, (3 * c3) % 5) (c4, (4 * c4) % 5))))) = true := by
  decide

lemma mask6_has_bit (m : ℕ) (h1 : 1 ≤ m) (h2 : m < 64) :
    ((m &&& 1) != 0) = true ∨ ((m &&& 2) != 0) = true ∨ ((m &&& 4) != 0) = true ∨
    ((m &&& 8) != 0) = true ∨ ((m &&& 16) != 0) = true ∨ ((m &&& 32) != 0) = true := by
  interval_cases m <;> decide

lemma mask4_has_bit (m : ℕ) (h1 : 1 ≤ m) (h2 : m < 16) :
    ((m &&& 1) != 0) = true ∨ ((m &&& 2) != 0) = true ∨
    ((m &&& 4) != 0) = true ∨ ((m &&& 8) != 0) = true := by
  interval_cases m <;> decide

/-- Cost table for base `A = (1, 1, 1)` and base `B = (1, 1, 2)` in `ZMod 5`. -/
def costA (r : ℕ) : ℕ :=
  match r % 5 with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | _ => 99

def costB (r : ℕ) : ℕ :=
  match r % 5 with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | _ => 3

/-- Check whether some nonempty subset of a 4-tuple `(v0, v1, v2, v3)` over `ℕ × ℕ` satisfies
`|U| + cx((-sx) % 5) + cy((-sy) % 5) ≤ 5`. -/
def ok4Tuple (cx cy : ℕ → ℕ) (v0 v1 v2 v3 : ℕ × ℕ) : Bool :=
  (List.range 15).any fun mask' =>
    let mask := mask' + 1
    let b0 := (mask &&& 1) != 0
    let b1 := (mask &&& 2) != 0
    let b2 := (mask &&& 4) != 0
    let b3 := (mask &&& 8) != 0
    let cnt := (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)
    let sx := (if b0 then v0.1 else 0) + (if b1 then v1.1 else 0) + (if b2 then v2.1 else 0) + (if b3 then v3.1 else 0)
    let sy := (if b0 then v0.2 else 0) + (if b1 then v1.2 else 0) + (if b2 then v2.2 else 0) + (if b3 then v3.2 else 0)
    decide (cnt + cx ((5 - sx % 5) % 5) + cy ((5 - sy % 5) % 5) ≤ 5)

def survBB : List (ℕ × ℕ) := [(1, 1), (1, 2), (2, 1)]
def survAB : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (3, 1)]
def survAA : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]

def checkAllNonConst4 (cx cy : ℕ → ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let n := L.length
  (List.range n).all fun i =>
    (List.range (n - i)).all fun dj =>
      let j := i + dj
      (List.range (n - j)).all fun dk =>
        let k := j + dk
        (List.range (n - k)).all fun dl =>
          let l := k + dl
          if i == l then true
          else ok4Tuple cx cy (L.getD i (0, 0)) (L.getD j (0, 0)) (L.getD k (0, 0)) (L.getD l (0, 0))

lemma check_BB_ok : checkAllNonConst4 costB costB survBB = true := by decide
lemma check_AB_ok : checkAllNonConst4 costA costB survAB = true := by decide
lemma check_AA_ok : checkAllNonConst4 costA costA survAA = true := by decide

def checkSurvComplete (cx cy : ℕ → ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (List.range 4).all fun a' =>
    (List.range 4).all fun b' =>
      let a := a' + 1; let b := b' + 1
      L.contains (a, b) || decide (1 + cx ((5 - a) % 5) + cy ((5 - b) % 5) ≤ 5)

lemma survBB_complete : checkSurvComplete costB costB survBB = true := by decide
lemma survAB_complete : checkSurvComplete costA costB survAB = true := by decide
lemma survAA_complete : checkSurvComplete costA costA survAA = true := by decide

/-- The 6 standard line representatives in `𝔽_5^2`. -/
def stdLines2 : Fin 6 → (Fin 2 → ZMod 5) :=
  ![ ![1, 0], ![0, 1], ![1, 1], ![1, 2], ![1, 3], ![1, 4] ]

lemma stdLines2_disj : ∀ k₁ k₂ : Fin 6, k₁ ≠ k₂ → ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 →
    a • stdLines2 k₁ ≠ b • stdLines2 k₂ := by
  decide

lemma stdLines2_det_ne_zero : ∀ k₁ k₂ : Fin 6, k₁ ≠ k₂ →
    stdLines2 k₁ 0 * stdLines2 k₂ 1 - stdLines2 k₁ 1 * stdLines2 k₂ 0 ≠ 0 := by
  decide

lemma stdLines2_slope_find : ∀ (lam : ZMod 5) (_hlam : lam ≠ 0) (t : Fin 4),
    ∃ k : Fin 6, k ≠ 0 ∧ k ≠ 1 ∧
      lam * (stdLines2 k 1) = ((t.val + 1 : ℕ) : ZMod 5) ∧ stdLines2 k 0 = 1 := by
  decide

lemma classify_3_f5_pure : ∀ x y z : ZMod 5,
    x ≠ 0 → y ≠ 0 → z ≠ 0 → x + y ≠ 0 → x + z ≠ 0 → y + z ≠ 0 → x + y + z ≠ 0 →
    ∃ u : ZMod 5, u ≠ 0 ∧
      ((u * x = 1 ∧ u * y = 1 ∧ u * z = 1) ∨
       (u * x = 1 ∧ u * y = 1 ∧ u * z = 2) ∨
       (u * x = 1 ∧ u * y = 2 ∧ u * z = 1) ∨
       (u * x = 2 ∧ u * y = 1 ∧ u * z = 1)) := by
  decide

lemma zmod5_neg_val : ∀ z : ZMod 5, z ≠ 0 → (-z).val = (5 - z.val) % 5 := by
  decide

lemma zmod5_neg_natCast_val (s : ℕ) : (-(s : ZMod 5)).val = (5 - s % 5) % 5 := by
  have h1 : (s : ZMod 5) = ((s % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod s 5).symm
  rw [h1]
  have hlt : s % 5 < 5 := Nat.mod_lt s (by omega)
  generalize s % 5 = r at hlt ⊢
  interval_cases r <;> decide

lemma exists_sub_costA (r : ZMod 5) (hr : costA r.val < 5) :
    ∃ I : Finset (Fin 3), I.card = costA r.val ∧
      ∑ i ∈ I, (![(1 : ZMod 5), 1, 1] : Fin 3 → ZMod 5) i = r := by
  fin_cases r
  · exact ⟨∅, rfl, rfl⟩
  · exact ⟨{0}, rfl, rfl⟩
  · exact ⟨{0, 1}, by decide, by rw [Finset.sum_pair (by decide)]; rfl⟩
  · exact ⟨Finset.univ, by decide, by rw [Fin.sum_univ_three]; rfl⟩
  · exfalso; revert hr; decide

lemma exists_sub_costB (r : ZMod 5) :
    ∃ I : Finset (Fin 3), I.card = costB r.val ∧
      ∑ i ∈ I, (![(1 : ZMod 5), 1, 2] : Fin 3 → ZMod 5) i = r := by
  fin_cases r
  · exact ⟨∅, rfl, rfl⟩
  · exact ⟨{0}, rfl, rfl⟩
  · exact ⟨{2}, rfl, by simp; rfl⟩
  · exact ⟨{0, 2}, by decide, by rw [Finset.sum_pair (by decide)]; rfl⟩
  · exact ⟨Finset.univ, by decide, by rw [Fin.sum_univ_three]; rfl⟩

lemma zmod5_cases (a : ZMod 5) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  decide +revert

lemma card_erase_zero_zmod5 : (Finset.univ.erase (0 : ZMod 5)).card = 4 := by decide

lemma card_f5_sq : (Finset.univ : Finset (Fin 2 → ZMod 5)).card = 25 := by decide

lemma card_erase_zero_f5_cube : (Finset.univ.erase (0 : Fin 3 → ZMod 5)).card = 124 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
  simp [ZMod.card]

end FiniteChecksF5Sq

section EtaFiveSq

/-- Every sequence of length `13` over `C_5^2` has a nonempty zero-sum of length `≤ 5`
(5-line proof from Olson's theorem on `C_5^3` and `C_5^2`). -/
theorem hasBoundedZeroSum_five_sq (S : Fin 13 → (Fin 2 → ZMod 5)) :
    HasBoundedZeroSum 5 S := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let S3 : Fin 13 → (Fin 3 → ZMod 5) := fun i => Fin.snoc (S i) 1
  have hD3 : Constant53.davenportConstant (Fin 3 → ZMod 5) ≤ 13 := by
    rw [davenportConstant_prime 5]
  obtain ⟨T, hTne, hTsum⟩ := hasZeroSum_of_davenportConstant_le (G := Fin 3 → ZMod 5) hD3 S3
  have hTsum2 : ∑ i ∈ T, S i = 0 := by
    ext j
    have hj := congrArg (fun v : Fin 3 → ZMod 5 => v j.castSucc) hTsum
    simp only [Finset.sum_apply, S3, Fin.snoc_castSucc, Pi.zero_apply] at hj ⊢
    exact hj
  have hTdvd : 5 ∣ T.card := by
    have hlast := congrArg (fun v : Fin 3 → ZMod 5 => v (Fin.last 2)) hTsum
    simp only [Finset.sum_apply, S3, Fin.snoc_last, Finset.sum_const, nsmul_eq_mul, mul_one,
      Pi.zero_apply] at hlast
    exact (ZMod.natCast_eq_zero_iff T.card 5).mp hlast
  have hTle13 : T.card ≤ 13 := by have := Finset.card_le_univ T; simpa using this
  have hTpos : 0 < T.card := hTne.card_pos
  rcases hTdvd with ⟨c, hc⟩
  have hc12 : c = 1 ∨ c = 2 := by omega
  rcases hc12 with rfl | rfl
  · exact ⟨T, hTne, by omega, hTsum2⟩
  · obtain ⟨t₀, ht₀⟩ := hTne
    let T' := T.erase t₀
    have hT'_card : T'.card = 9 := by
      have h1 : T'.card + 1 = T.card := Finset.card_erase_add_one ht₀
      omega
    let e : Fin 9 ≃ T' := (Fintype.equivFinOfCardEq (by simp [hT'_card])).symm
    have hD2 : Constant53.davenportConstant (Fin 2 → ZMod 5) ≤ 9 := by
      have h := davenportConstant_prime_pow_rank_le 5 1 2
      simp only [pow_one] at h
      exact h
    obtain ⟨Y₀, hY₀ne, hY₀sum⟩ :=
      hasZeroSum_of_davenportConstant_le (G := Fin 2 → ZMod 5) hD2 (fun i => S (e i).val)
    let emb : Fin 9 ↪ Fin 13 := ⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h)⟩
    let Y : Finset (Fin 13) := Y₀.map emb
    have hYsub' : Y ⊆ T' := fun x hx => by
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact (e i).property
    have hYsub : Y ⊆ T := hYsub'.trans (Finset.erase_subset t₀ T)
    have hYne : Y.Nonempty := hY₀ne.map
    have hYsum : ∑ x ∈ Y, S x = 0 := by rw [Finset.sum_map]; exact hY₀sum
    let W : Finset (Fin 13) := T \ Y
    have hWne : W.Nonempty := ⟨t₀, Finset.mem_sdiff.mpr ⟨ht₀, fun hx => (Finset.mem_erase.mp (hYsub' hx)).1 rfl⟩⟩
    have hWsum : ∑ x ∈ W, S x = 0 := by
      have hsp := Finset.sum_sdiff hYsub (f := S)
      rw [hYsum, add_zero] at hsp; rw [hsp, hTsum2]
    have hcards : Y.card + W.card = 10 := by
      rw [Finset.card_sdiff_of_subset hYsub, hc]
      have := Finset.card_le_card hYsub; omega
    by_cases hYle : Y.card ≤ 5
    · exact ⟨Y, hYne, hYle, hYsum⟩
    · exact ⟨W, hWne, by omega, hWsum⟩

/-- `η(C_5^2) = s_{≤ 5}(C_5^2) ≤ 13`. -/
theorem etaConstant_five_sq_le :
    etaConstant 5 (Fin 2 → ZMod 5) ≤ 13 :=
  sLeConstant_le_of_forall hasBoundedZeroSum_five_sq

end EtaFiveSq

section F5SqLineCaps

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Soundness of `hasShortZS6Bool`: if it returns `true`, then the 6-tuple over `Fin 2 → ZMod 5`
has a nonempty zero-sum subsequence of length `≤ 5`. -/
lemma hasBoundedZeroSum_of_hasShortZS6Bool {v0 v1 v2 v3 v4 v5 : ℕ × ℕ}
    (h : hasShortZS6Bool v0 v1 v2 v3 v4 v5 = true) :
    HasBoundedZeroSum 5
      (![ ![(v0.1 : ZMod 5), (v0.2 : ZMod 5)],
          ![(v1.1 : ZMod 5), (v1.2 : ZMod 5)],
          ![(v2.1 : ZMod 5), (v2.2 : ZMod 5)],
          ![(v3.1 : ZMod 5), (v3.2 : ZMod 5)],
          ![(v4.1 : ZMod 5), (v4.2 : ZMod 5)],
          ![(v5.1 : ZMod 5), (v5.2 : ZMod 5)] ] : Fin 6 → (Fin 2 → ZMod 5)) := by
  unfold hasShortZS6Bool at h
  rw [List.any_eq_true] at h
  rcases h with ⟨mask', hmask'_mem, hcond⟩
  rw [List.mem_range] at hmask'_mem
  simp only [decide_eq_true_eq] at hcond
  set mask := mask' + 1
  let bits : Fin 6 → Bool := ![ (mask &&& 1) != 0, (mask &&& 2) != 0, (mask &&& 4) != 0,
                                (mask &&& 8) != 0, (mask &&& 16) != 0, (mask &&& 32) != 0 ]
  let I : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => bits i = true)
  have hIcard : I.card = (if bits 0 = true then 1 else 0) + (if bits 1 = true then 1 else 0) +
      (if bits 2 = true then 1 else 0) + (if bits 3 = true then 1 else 0) +
      (if bits 4 = true then 1 else 0) + (if bits 5 = true then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_six]
  have hIne : I.Nonempty := by
    rcases mask6_has_bit mask (by omega) (by omega) with hb | hb | hb | hb | hb | hb
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hb⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hb⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ 2, hb⟩⟩
    · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ 3, hb⟩⟩
    · exact ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_univ 4, hb⟩⟩
    · exact ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_univ 5, hb⟩⟩
  refine ⟨I, hIne, ?_, ?_⟩
  · rw [hIcard]; simpa [bits] using hcond.1
  · ext c
    rw [Finset.sum_apply, Pi.zero_apply]
    fin_cases c
    · change ∑ i ∈ I, (![ ![(v0.1 : ZMod 5), (v0.2 : ZMod 5)],
                       ![(v1.1 : ZMod 5), (v1.2 : ZMod 5)],
                       ![(v2.1 : ZMod 5), (v2.2 : ZMod 5)],
                       ![(v3.1 : ZMod 5), (v3.2 : ZMod 5)],
                       ![(v4.1 : ZMod 5), (v4.2 : ZMod 5)],
                       ![(v5.1 : ZMod 5), (v5.2 : ZMod 5)] ] : Fin 6 → (Fin 2 → ZMod 5)) i 0 = 0
      rw [Finset.sum_filter, Fin.sum_univ_six]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← Nat.cast_zero (R := ZMod 5), ← Nat.cast_ite, ← Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff _ 5).mpr (Nat.dvd_of_mod_eq_zero (by simpa [bits] using hcond.2.1))
    · change ∑ i ∈ I, (![ ![(v0.1 : ZMod 5), (v0.2 : ZMod 5)],
                       ![(v1.1 : ZMod 5), (v1.2 : ZMod 5)],
                       ![(v2.1 : ZMod 5), (v2.2 : ZMod 5)],
                       ![(v3.1 : ZMod 5), (v3.2 : ZMod 5)],
                       ![(v4.1 : ZMod 5), (v4.2 : ZMod 5)],
                       ![(v5.1 : ZMod 5), (v5.2 : ZMod 5)] ] : Fin 6 → (Fin 2 → ZMod 5)) i 1 = 0
      rw [Finset.sum_filter, Fin.sum_univ_six]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← Nat.cast_zero (R := ZMod 5), ← Nat.cast_ite, ← Nat.cast_add]
      exact (ZMod.natCast_eq_zero_iff _ 5).mpr (Nat.dvd_of_mod_eq_zero (by simpa [bits] using hcond.2.2))

/-- Normalized `f(5, 1) ≤ 5`. -/
lemma f5_1_normalized (c1 c2 c3 c4 : ZMod 5)
    (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) (hc4 : c4 ≠ 0) :
    HasBoundedZeroSum 5
      (![ ![1, 0], ![0, 1], ![c1, c1], ![c2, 2 * c2], ![c3, 3 * c3], ![c4, 4 * c4] ] :
        Fin 6 → (Fin 2 → ZMod 5)) := by
  have hlt : ∀ c : ZMod 5, c ≠ 0 → c.val - 1 < 4 ∧ (c.val - 1) + 1 = c.val := by
    intro c hc
    have hpos : 0 < c.val := Nat.pos_of_ne_zero (fun h => hc (by rw [← ZMod.natCast_zmod_val c, h]; simp))
    have hlt5 : c.val < 5 := c.val_lt
    omega
  have h1 := hlt c1 hc1; have h2 := hlt c2 hc2; have h3 := hlt c3 hc3; have h4 := hlt c4 hc4
  have hbool : hasShortZS6Bool (1, 0) (0, 1) (c1.val, c1.val) (c2.val, (2 * c2.val) % 5)
      (c3.val, (3 * c3.val) % 5) (c4.val, (4 * c4.val) % 5) = true := by
    have hall := f5_1_bool_check
    rw [List.all_eq_true] at hall
    have h_a1 := hall (c1.val - 1) (List.mem_range.mpr h1.1)
    rw [List.all_eq_true] at h_a1
    have h_a2 := h_a1 (c2.val - 1) (List.mem_range.mpr h2.1)
    rw [List.all_eq_true] at h_a2
    have h_a3 := h_a2 (c3.val - 1) (List.mem_range.mpr h3.1)
    rw [List.all_eq_true] at h_a3
    have h_a4 := h_a3 (c4.val - 1) (List.mem_range.mpr h4.1)
    rwa [h1.2, h2.2, h3.2, h4.2] at h_a4
  have hzs := hasBoundedZeroSum_of_hasShortZS6Bool hbool
  have heq :
      (![ ![(1 : ZMod 5), (0 : ZMod 5)],
          ![(0 : ZMod 5), (1 : ZMod 5)],
          ![(c1.val : ZMod 5), (c1.val : ZMod 5)],
          ![(c2.val : ZMod 5), (((2 * c2.val) % 5 : ℕ) : ZMod 5)],
          ![(c3.val : ZMod 5), (((3 * c3.val) % 5 : ℕ) : ZMod 5)],
          ![(c4.val : ZMod 5), (((4 * c4.val) % 5 : ℕ) : ZMod 5)] ] : Fin 6 → (Fin 2 → ZMod 5)) =
      ![ ![1, 0], ![0, 1], ![c1, c1], ![c2, 2 * c2], ![c3, 3 * c3], ![c4, 4 * c4] ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ZMod.natCast_mod]
  convert hzs using 1
  exact heq.symm

lemma hasBoundedZeroSum_comp_addEquiv {G : Type*} [AddCommGroup G] {L n : ℕ}
    (e : G ≃+ G) (S : Fin n → G) :
    HasBoundedZeroSum L (e ∘ S) ↔ HasBoundedZeroSum L S := by
  constructor
  · rintro ⟨I, hne, hcard, hsum⟩
    refine ⟨I, hne, hcard, e.injective ?_⟩
    rw [map_sum, map_zero]; exact hsum
  · rintro ⟨I, hne, hcard, hsum⟩
    refine ⟨I, hne, hcard, ?_⟩
    change ∑ i ∈ I, e (S i) = 0
    rw [← map_sum, hsum, map_zero]

lemma exists_stdLine2 (v : Fin 2 → ZMod 5) (hv : v ≠ 0) :
    ∃ k : Fin 6, ∃ c : ZMod 5, c ≠ 0 ∧ v = c • stdLines2 k := by
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := fun h => hv (by ext i; fin_cases i <;> assumption)
    exact ⟨1, v 1, h1, by ext i; fin_cases i <;> simp [stdLines2, h0]⟩
  · let s : ZMod 5 := (v 0)⁻¹ * v 1
    have hv1 : v 1 = v 0 * s := by dsimp [s]; rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    have hs := zmod5_cases s
    rcases hs with h | h | h | h | h
    · exact ⟨0, v 0, h0, by ext i; fin_cases i <;> simp [stdLines2, hv1, h]⟩
    · exact ⟨2, v 0, h0, by ext i; fin_cases i <;> simp [stdLines2, hv1, h]⟩
    · exact ⟨3, v 0, h0, by ext i; fin_cases i <;> simp [stdLines2, hv1, h]⟩
    · exact ⟨4, v 0, h0, by ext i; fin_cases i <;> simp [stdLines2, hv1, h]⟩
    · exact ⟨5, v 0, h0, by ext i; fin_cases i <;> simp [stdLines2, hv1, h]⟩

/-- Any sequence over `𝔽_5^2 \ {0}` with NO nonempty zero-sum of length `≤ 5` occupies at most
5 of the 6 one-dimensional lines (`f(5, 1) ≤ 5`). -/
lemma f5_1_at_most_five_lines {n : ℕ} (S : Fin n → (Fin 2 → ZMod 5))
    (hno : ¬ HasBoundedZeroSum 5 S) :
    ∃ k : Fin 6, ∀ i : Fin n, ∀ c : ZMod 5, c ≠ 0 → S i ≠ c • stdLines2 k := by
  by_contra hall
  push Not at hall
  choose idx c hc hEq using hall
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ heq
    by_contra hne
    have h1 := hEq k₁; rw [heq] at h1
    exact stdLines2_disj k₁ k₂ hne (c k₁) (c k₂) (hc k₁) (hc k₂) (h1.symm.trans (hEq k₂))
  let e : (Fin 2 → ZMod 5) ≃+ (Fin 2 → ZMod 5) :=
    { toFun := fun v => ![(c 0)⁻¹ * v 0, (c 1)⁻¹ * v 1]
      invFun := fun v => ![c 0 * v 0, c 1 * v 1]
      left_inv := fun v => by
        ext j; fin_cases j <;> simp [← mul_assoc, mul_inv_cancel₀ (hc 0), mul_inv_cancel₀ (hc 1)]
      right_inv := fun v => by
        ext j; fin_cases j <;> simp [← mul_assoc, inv_mul_cancel₀ (hc 0), inv_mul_cancel₀ (hc 1)]
      map_add' := fun u v => by ext j; fin_cases j <;> simp [mul_add] }
  let lam : ZMod 5 := (c 1)⁻¹ * c 0
  have hlam : lam ≠ 0 := mul_ne_zero (inv_ne_zero (hc 1)) (hc 0)
  have hslope_find : ∀ t : Fin 4, ∃ k : Fin 6, k ≠ 0 ∧ k ≠ 1 ∧
      lam * (stdLines2 k 1) = ((t.val + 1 : ℕ) : ZMod 5) ∧
      e (S (idx k)) = ![(c 0)⁻¹ * c k, ((t.val + 1 : ℕ) : ZMod 5) * ((c 0)⁻¹ * c k)] := by
    intro t
    obtain ⟨k, hk0, hk1, hslope, hk_x⟩ := stdLines2_slope_find lam hlam t
    refine ⟨k, hk0, hk1, hslope, ?_⟩
    rw [hEq k]
    ext j; fin_cases j
    · simp [e, hk_x]
    · change (c 1)⁻¹ * (c k * stdLines2 k 1) = ((t.val + 1 : ℕ) : ZMod 5) * ((c 0)⁻¹ * c k)
      have hc0 := hc 0
      have h1 : (c 1)⁻¹ * (c k * stdLines2 k 1) = (lam * stdLines2 k 1) * ((c 0)⁻¹ * c k) := by
        dsimp [lam]; field_simp [hc0]
      rw [h1, hslope]
  choose k_of hk0 hk1 hk_slope hk_eq using hslope_find
  have hk_inj : Function.Injective k_of := by
    intro t₁ t₂ heq
    have h1 := hk_slope t₁; rw [heq, hk_slope t₂] at h1
    have hmod : t₁.val + 1 ≡ t₂.val + 1 [MOD 5] := (ZMod.natCast_eq_natCast_iff _ _ 5).mp h1.symm
    have ht1 : t₁.val + 1 < 5 := by omega
    have ht2 : t₂.val + 1 < 5 := by omega
    have hv : t₁.val + 1 = t₂.val + 1 := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at hmod; exact hmod
    exact Fin.ext (by omega)
  let pick : Fin 6 → Fin n := ![idx 0, idx 1, idx (k_of 0), idx (k_of 1), idx (k_of 2), idx (k_of 3)]
  have hpick_inj : Function.Injective pick := by
    intro a b hab
    have hk_eq' : (![0, 1, k_of 0, k_of 1, k_of 2, k_of 3] : Fin 6 → Fin 6) a =
        (![0, 1, k_of 0, k_of 1, k_of 2, k_of 3] : Fin 6 → Fin 6) b := by
      apply hidx_inj
      fin_cases a <;> fin_cases b <;> exact hab
    fin_cases a <;> fin_cases b <;> simp at hk_eq' ⊢
    all_goals first
      | exact absurd hk_eq'.symm (hk0 _)
      | exact absurd hk_eq'.symm (hk1 _)
      | exact absurd hk_eq' (hk0 _)
      | exact absurd hk_eq' (hk1 _)
      | (have := hk_inj hk_eq'; exact absurd this (by decide))
  have hpick_val : e ∘ S ∘ pick =
      ![ ![1, 0], ![0, 1],
         ![(c 0)⁻¹ * c (k_of 0), (c 0)⁻¹ * c (k_of 0)],
         ![(c 0)⁻¹ * c (k_of 1), 2 * ((c 0)⁻¹ * c (k_of 1))],
         ![(c 0)⁻¹ * c (k_of 2), 3 * ((c 0)⁻¹ * c (k_of 2))],
         ![(c 0)⁻¹ * c (k_of 3), 4 * ((c 0)⁻¹ * c (k_of 3))] ] := by
    ext i j
    fin_cases i
    · change e (S (idx 0)) j = (![1, 0] : Fin 2 → ZMod 5) j
      rw [hEq 0]; fin_cases j <;> simp [e, stdLines2, inv_mul_cancel₀ (hc 0)]
    · change e (S (idx 1)) j = (![0, 1] : Fin 2 → ZMod 5) j
      rw [hEq 1]; fin_cases j <;> simp [e, stdLines2, inv_mul_cancel₀ (hc 1)]
    · simpa [pick] using congrArg (fun v : Fin 2 → ZMod 5 => v j) (hk_eq 0)
    · simpa [pick] using congrArg (fun v : Fin 2 → ZMod 5 => v j) (hk_eq 1)
    · simpa [pick] using congrArg (fun v : Fin 2 → ZMod 5 => v j) (hk_eq 2)
    · simpa [pick] using congrArg (fun v : Fin 2 → ZMod 5 => v j) (hk_eq 3)
  obtain ⟨I, hIne, hIcard, hIsum⟩ := f5_1_normalized
    ((c 0)⁻¹ * c (k_of 0)) ((c 0)⁻¹ * c (k_of 1)) ((c 0)⁻¹ * c (k_of 2)) ((c 0)⁻¹ * c (k_of 3))
    (mul_ne_zero (inv_ne_zero (hc 0)) (hc _))
    (mul_ne_zero (inv_ne_zero (hc 0)) (hc _))
    (mul_ne_zero (inv_ne_zero (hc 0)) (hc _))
    (mul_ne_zero (inv_ne_zero (hc 0)) (hc _))
  rw [← hpick_val] at hIsum
  apply hno
  rw [← hasBoundedZeroSum_comp_addEquiv e S]
  refine ⟨I.image pick, hIne.image pick, (Finset.card_image_le).trans hIcard, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => hpick_inj h)]
  exact hIsum

/-- **`f(5, 2) ≤ 10`**. -/
lemma f5_2_le_10 {n : ℕ} (S : Fin n → (Fin 2 → ZMod 5))
    (hno : ¬ HasBoundedZeroSum 5 S)
    (hline2 : ∀ k : Fin 6, (Finset.univ.filter (fun i : Fin n => ∃ c : ZMod 5, c ≠ 0 ∧ S i = c • stdLines2 k)).card ≤ 2) :
    n ≤ 10 := by
  have hS0 : ∀ i : Fin n, S i ≠ 0 := fun i hi =>
    hno ⟨{i}, Finset.singleton_nonempty i, by simp, by simp [hi]⟩
  obtain ⟨k₀, hk₀⟩ := f5_1_at_most_five_lines S hno
  let fiber : Fin 6 → Finset (Fin n) := fun k =>
    Finset.univ.filter (fun i : Fin n => ∃ c : ZMod 5, c ≠ 0 ∧ S i = c • stdLines2 k)
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ (Finset.univ.erase k₀).biUnion fiber := by
    intro i _
    obtain ⟨k, c, hc, hEq⟩ := exists_stdLine2 (S i) (hS0 i)
    have hkne : k ≠ k₀ := fun h => hk₀ i c hc (h ▸ hEq)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, c, hc, hEq⟩⟩
  calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ ≤ ((Finset.univ.erase k₀).biUnion fiber).card := Finset.card_le_card hcover
    _ ≤ ∑ k ∈ Finset.univ.erase k₀, (fiber k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.univ.erase k₀, 2 := Finset.sum_le_sum fun k _ => hline2 k
    _ = 10 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀)]; rfl

lemma classify_3_f5 (x y z : ZMod 5) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hno : ¬ HasBoundedZeroSum 5 (![x, y, z] : Fin 3 → ZMod 5)) :
    ∃ u : ZMod 5, u ≠ 0 ∧
      ((u * x = 1 ∧ u * y = 1 ∧ u * z = 1) ∨
       (u * x = 1 ∧ u * y = 1 ∧ u * z = 2) ∨
       (u * x = 1 ∧ u * y = 2 ∧ u * z = 1) ∨
       (u * x = 2 ∧ u * y = 1 ∧ u * z = 1)) := by
  have hxy : x + y ≠ 0 := fun h => hno ⟨{0, 1}, ⟨0, by simp⟩, by decide, by simp [h]⟩
  have hxz : x + z ≠ 0 := fun h => hno ⟨{0, 2}, ⟨0, by simp⟩, by decide, by simp [h]⟩
  have hyz : y + z ≠ 0 := fun h => hno ⟨{1, 2}, ⟨1, by simp⟩, by decide, by simp [h]⟩
  have hxyz : x + y + z ≠ 0 := fun h =>
    hno ⟨Finset.univ, ⟨0, by simp⟩, by decide, by rw [Fin.sum_univ_three]; exact h⟩
  exact classify_3_f5_pure x y z hx hy hz hxy hxz hyz hxyz

lemma hasBoundedZeroSum_of_cost_le {n : ℕ} (S : Fin n → (Fin 2 → ZMod 5))
    (bx by_ : Fin 3 → ZMod 5) (cx cy : ℕ → ℕ)
    (hcx : ∀ r : ZMod 5, cx r.val ≤ 4 → ∃ I : Finset (Fin 3), I.card = cx r.val ∧ ∑ i ∈ I, bx i = r)
    (hcy : ∀ r : ZMod 5, cy r.val ≤ 4 → ∃ I : Finset (Fin 3), I.card = cy r.val ∧ ∑ i ∈ I, by_ i = r)
    (fx fy : Fin 3 ↪ Fin n) (hdisj_xy : Disjoint (Finset.univ.map fx) (Finset.univ.map fy))
    (hfx : ∀ i, S (fx i) = ![bx i, 0]) (hfy : ∀ i, S (fy i) = ![0, by_ i])
    (U : Finset (Fin n)) (hUne : U.Nonempty)
    (hUx : Disjoint U (Finset.univ.map fx)) (hUy : Disjoint U (Finset.univ.map fy))
    (hcost : U.card + cx ((-(∑ u ∈ U, S u 0)).val) + cy ((-(∑ u ∈ U, S u 1)).val) ≤ 5) :
    HasBoundedZeroSum 5 S := by
  have hUpos : 1 ≤ U.card := hUne.card_pos
  obtain ⟨Ix, hIxcard, hIxsum⟩ := hcx (-(∑ u ∈ U, S u 0)) (by omega)
  obtain ⟨Iy, hIycard, hIysum⟩ := hcy (-(∑ u ∈ U, S u 1)) (by omega)
  let Jx := Ix.map fx
  let Jy := Iy.map fy
  have hJx_sub : Jx ⊆ Finset.univ.map fx := Finset.map_subset_map.mpr (Finset.subset_univ Ix)
  have hJy_sub : Jy ⊆ Finset.univ.map fy := Finset.map_subset_map.mpr (Finset.subset_univ Iy)
  have hd1 : Disjoint U Jx := hUx.mono_right hJx_sub
  have hd2 : Disjoint U Jy := hUy.mono_right hJy_sub
  have hd3 : Disjoint Jx Jy := hdisj_xy.mono hJx_sub hJy_sub
  have hd12 : Disjoint (U ∪ Jx) Jy := Finset.disjoint_union_left.mpr ⟨hd2, hd3⟩
  refine ⟨U ∪ Jx ∪ Jy, hUne.mono (Finset.subset_union_left.trans Finset.subset_union_left), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1,
        Finset.card_map, Finset.card_map, hIxcard, hIycard]
    exact hcost
  · rw [Finset.sum_union hd12, Finset.sum_union hd1]
    have hSx : ∑ x ∈ Jx, S x = ![-(∑ u ∈ U, S u 0), 0] := by
      rw [Finset.sum_map]
      ext c; rw [Finset.sum_apply]; fin_cases c
      · simp [hfx, hIxsum]
      · simp [hfx]
    have hSy : ∑ x ∈ Jy, S x = ![0, -(∑ u ∈ U, S u 1)] := by
      rw [Finset.sum_map]
      ext c; rw [Finset.sum_apply]; fin_cases c
      · simp [hfy]
      · simp [hfy, hIysum]
    rw [hSx, hSy]
    ext c; fin_cases c
    · change (∑ x ∈ U, S x) 0 + -(∑ u ∈ U, S u 0) + 0 = 0
      rw [Finset.sum_apply]; ring
    · change (∑ x ∈ U, S x) 1 + 0 + -(∑ u ∈ U, S u 1) = 0
      rw [Finset.sum_apply]; ring

lemma hasBoundedZeroSum_of_ok4Tuple {n : ℕ} (S : Fin n → (Fin 2 → ZMod 5))
    (bx by_ : Fin 3 → ZMod 5) (cx cy : ℕ → ℕ)
    (hcx : ∀ r : ZMod 5, cx r.val ≤ 4 → ∃ I : Finset (Fin 3), I.card = cx r.val ∧ ∑ i ∈ I, bx i = r)
    (hcy : ∀ r : ZMod 5, cy r.val ≤ 4 → ∃ I : Finset (Fin 3), I.card = cy r.val ∧ ∑ i ∈ I, by_ i = r)
    (fx fy : Fin 3 ↪ Fin n) (hdisj_xy : Disjoint (Finset.univ.map fx) (Finset.univ.map fy))
    (hfx : ∀ i, S (fx i) = ![bx i, 0]) (hfy : ∀ i, S (fy i) = ![0, by_ i])
    (ft : Fin 4 ↪ Fin n)
    (hTx : Disjoint (Finset.univ.map ft) (Finset.univ.map fx))
    (hTy : Disjoint (Finset.univ.map ft) (Finset.univ.map fy))
    (hok : ok4Tuple cx cy
      ((S (ft 0) 0).val, (S (ft 0) 1).val) ((S (ft 1) 0).val, (S (ft 1) 1).val)
      ((S (ft 2) 0).val, (S (ft 2) 1).val) ((S (ft 3) 0).val, (S (ft 3) 1).val) = true) :
    HasBoundedZeroSum 5 S := by
  unfold ok4Tuple at hok
  rw [List.any_eq_true] at hok
  rcases hok with ⟨mask', hmask'_mem, hcond⟩
  rw [List.mem_range] at hmask'_mem
  simp only [decide_eq_true_eq] at hcond
  set mask := mask' + 1
  let bits : Fin 4 → Bool := ![(mask &&& 1) != 0, (mask &&& 2) != 0, (mask &&& 4) != 0, (mask &&& 8) != 0]
  let U₀ : Finset (Fin 4) := Finset.univ.filter (fun i : Fin 4 => bits i = true)
  let U : Finset (Fin n) := U₀.map ft
  have hU₀ne : U₀.Nonempty := by
    rcases mask4_has_bit mask (by omega) (by omega) with hb | hb | hb | hb
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hb⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hb⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ 2, hb⟩⟩
    · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ 3, hb⟩⟩
  have hUcard : U.card = (if bits 0 = true then 1 else 0) + (if bits 1 = true then 1 else 0) +
      (if bits 2 = true then 1 else 0) + (if bits 3 = true then 1 else 0) := by
    rw [Finset.card_map, Finset.card_filter, Fin.sum_univ_four]
  have hsx : (-(∑ u ∈ U, S u 0)).val =
      (5 - ((if bits 0 = true then (S (ft 0) 0).val else 0) + (if bits 1 = true then (S (ft 1) 0).val else 0) +
            (if bits 2 = true then (S (ft 2) 0).val else 0) + (if bits 3 = true then (S (ft 3) 0).val else 0)) % 5) % 5 := by
    rw [← zmod5_neg_natCast_val]
    congr 2
    rw [Finset.sum_map, Finset.sum_filter, Fin.sum_univ_four]
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, ZMod.natCast_zmod_val]
  have hsy : (-(∑ u ∈ U, S u 1)).val =
      (5 - ((if bits 0 = true then (S (ft 0) 1).val else 0) + (if bits 1 = true then (S (ft 1) 1).val else 0) +
            (if bits 2 = true then (S (ft 2) 1).val else 0) + (if bits 3 = true then (S (ft 3) 1).val else 0)) % 5) % 5 := by
    rw [← zmod5_neg_natCast_val]
    congr 2
    rw [Finset.sum_map, Finset.sum_filter, Fin.sum_univ_four]
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, ZMod.natCast_zmod_val]
  refine hasBoundedZeroSum_of_cost_le S bx by_ cx cy hcx hcy fx fy hdisj_xy hfx hfy U hU₀ne.map
    (hTx.mono_left (Finset.map_subset_map.mpr (Finset.subset_univ U₀)))
    (hTy.mono_left (Finset.map_subset_map.mpr (Finset.subset_univ U₀))) ?_
  rw [hUcard, hsx, hsy]
  simpa [bits] using hcond

lemma hasBoundedZeroSum_of_four_outside {n : ℕ} (S : Fin n → (Fin 2 → ZMod 5))
    (bx by_ : Fin 3 → ZMod 5) (cx cy : ℕ → ℕ) (L : List (ℕ × ℕ))
    (hcx : ∀ r : ZMod 5, cx r.val ≤ 4 → ∃ I : Finset (Fin 3), I.card = cx r.val ∧ ∑ i ∈ I, bx i = r)
    (hcy : ∀ r : ZMod 5, cy r.val ≤ 4 → ∃ I : Finset (Fin 3), I.card = cy r.val ∧ ∑ i ∈ I, by_ i = r)
    (hcomp : checkSurvComplete cx cy L = true)
    (h4ok : checkAllNonConst4 cx cy L = true)
    (fx fy : Fin 3 ↪ Fin n) (hdisj_xy : Disjoint (Finset.univ.map fx) (Finset.univ.map fy))
    (hfx : ∀ i, S (fx i) = ![bx i, 0]) (hfy : ∀ i, S (fy i) = ![0, by_ i])
    (ft : Fin 4 ↪ Fin n)
    (hTx : Disjoint (Finset.univ.map ft) (Finset.univ.map fx))
    (hTy : Disjoint (Finset.univ.map ft) (Finset.univ.map fy))
    (hnz : ∀ i : Fin 4, S (ft i) 0 ≠ 0 ∧ S (ft i) 1 ≠ 0)
    (hnonconst : ∃ a b : Fin 4, S (ft a) ≠ S (ft b)) :
    HasBoundedZeroSum 5 S := by
  have hval_in : ∀ i : Fin 4,
      (L.contains ((S (ft i) 0).val, (S (ft i) 1).val) = true) ∨ HasBoundedZeroSum 5 S := by
    intro i
    have h0pos : 0 < (S (ft i) 0).val := Nat.pos_of_ne_zero fun h =>
      (hnz i).1 (by rw [← ZMod.natCast_zmod_val (S (ft i) 0), h]; simp)
    have h1pos : 0 < (S (ft i) 1).val := Nat.pos_of_ne_zero fun h =>
      (hnz i).2 (by rw [← ZMod.natCast_zmod_val (S (ft i) 1), h]; simp)
    have h0lt : (S (ft i) 0).val < 5 := (S (ft i) 0).val_lt
    have h1lt : (S (ft i) 1).val < 5 := (S (ft i) 1).val_lt
    unfold checkSurvComplete at hcomp
    rw [List.all_eq_true] at hcomp
    have h1 := hcomp ((S (ft i) 0).val - 1) (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1
    have h2 := h1 ((S (ft i) 1).val - 1) (List.mem_range.mpr (by omega))
    have ha : (S (ft i) 0).val - 1 + 1 = (S (ft i) 0).val := by omega
    have hb : (S (ft i) 1).val - 1 + 1 = (S (ft i) 1).val := by omega
    rw [ha, hb, Bool.or_eq_true, decide_eq_true_eq] at h2
    rcases h2 with hmem | hle
    · exact Or.inl hmem
    · right
      refine hasBoundedZeroSum_of_cost_le S bx by_ cx cy hcx hcy fx fy hdisj_xy hfx hfy
        {ft i} (Finset.singleton_nonempty _)
        (hTx.mono_left (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
        (hTy.mono_left (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩))) ?_
      simp only [Finset.card_singleton, Finset.sum_singleton, zmod5_neg_val _ (hnz i).1, zmod5_neg_val _ (hnz i).2]
      exact hle
  rcases hval_in 0 with hL0 | hzs; swap; exact hzs
  rcases hval_in 1 with hL1 | hzs; swap; exact hzs
  rcases hval_in 2 with hL2 | hzs; swap; exact hzs
  rcases hval_in 3 with hL3 | hzs; swap; exact hzs
  have hfind : ∀ i : Fin 4, ∃ idx < L.length, L.getD idx (0, 0) = ((S (ft i) 0).val, (S (ft i) 1).val) := by
    intro i
    have hmem : ((S (ft i) 0).val, (S (ft i) 1).val) ∈ L := by
      have : L.contains ((S (ft i) 0).val, (S (ft i) 1).val) = true := by fin_cases i <;> assumption
      exact List.contains_iff_mem.mp this
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
    exact ⟨idx, hidx_lt, by rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]⟩
  choose pos hpos_lt hpos_eq using hfind
  let σ : Equiv.Perm (Fin 4) := Tuple.sort pos
  have h01 : pos (σ 0) ≤ pos (σ 1) := Tuple.monotone_sort pos (show (0 : Fin 4) ≤ 1 by decide)
  have h12 : pos (σ 1) ≤ pos (σ 2) := Tuple.monotone_sort pos (show (1 : Fin 4) ≤ 2 by decide)
  have h23 : pos (σ 2) ≤ pos (σ 3) := Tuple.monotone_sort pos (show (2 : Fin 4) ≤ 3 by decide)
  have h0_ne_3 : pos (σ 0) ≠ pos (σ 3) := by
    intro heq
    rcases hnonconst with ⟨a, b, hab⟩
    have hconst : ∀ x : Fin 4, pos x = pos (σ 0) := by
      intro x
      have hσ : σ (σ.symm x) = x := σ.apply_symm_apply x
      rw [← hσ]
      have hlo : pos (σ 0) ≤ pos (σ (σ.symm x)) := Tuple.monotone_sort pos (Fin.zero_le _)
      have hhi : pos (σ (σ.symm x)) ≤ pos (σ 3) := Tuple.monotone_sort pos (Fin.le_last _)
      omega
    have hEq_ab : ((S (ft a) 0).val, (S (ft a) 1).val) = ((S (ft b) 0).val, (S (ft b) 1).val) := by
      rw [← hpos_eq a, ← hpos_eq b, hconst a, hconst b]
    apply hab; ext c; fin_cases c
    · exact ZMod.val_injective 5 (congrArg Prod.fst hEq_ab)
    · exact ZMod.val_injective 5 (congrArg Prod.snd hEq_ab)
  have hok : ok4Tuple cx cy
      ((S (ft (σ 0)) 0).val, (S (ft (σ 0)) 1).val)
      ((S (ft (σ 1)) 0).val, (S (ft (σ 1)) 1).val)
      ((S (ft (σ 2)) 0).val, (S (ft (σ 2)) 1).val)
      ((S (ft (σ 3)) 0).val, (S (ft (σ 3)) 1).val) = true := by
    unfold checkAllNonConst4 at h4ok
    rw [List.all_eq_true] at h4ok
    have hi := h4ok (pos (σ 0)) (List.mem_range.mpr (hpos_lt (σ 0)))
    rw [List.all_eq_true] at hi
    have hj := hi (pos (σ 1) - pos (σ 0)) (List.mem_range.mpr (by have := hpos_lt (σ 1); omega))
    rw [List.all_eq_true] at hj
    have h1eq : pos (σ 0) + (pos (σ 1) - pos (σ 0)) = pos (σ 1) := by omega
    rw [h1eq] at hj
    have hk := hj (pos (σ 2) - pos (σ 1)) (List.mem_range.mpr (by have := hpos_lt (σ 2); omega))
    rw [List.all_eq_true] at hk
    have h2eq : pos (σ 1) + (pos (σ 2) - pos (σ 1)) = pos (σ 2) := by omega
    rw [h2eq] at hk
    have hl := hk (pos (σ 3) - pos (σ 2)) (List.mem_range.mpr (by have := hpos_lt (σ 3); omega))
    have h3eq : pos (σ 2) + (pos (σ 3) - pos (σ 2)) = pos (σ 3) := by omega
    rw [h3eq] at hl
    have hneq : (pos (σ 0) == pos (σ 3)) = false := beq_false_of_ne h0_ne_3
    simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hl
    rw [hpos_eq (σ 0), hpos_eq (σ 1), hpos_eq (σ 2), hpos_eq (σ 3)] at hl
    exact hl
  let ft' : Fin 4 ↪ Fin n := σ.toEmbedding.trans ft
  have hmap_eq : Finset.univ.map ft' = Finset.univ.map ft := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, ft', Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
  exact hasBoundedZeroSum_of_ok4Tuple S bx by_ cx cy hcx hcy fx fy hdisj_xy hfx hfy ft'
    (hmap_eq ▸ hTx) (hmap_eq ▸ hTy) hok

/-- Helper: given normalized `S₂` with 3 elements of type A/B on each axis and 4 non-constant
elements outside the axes, `S₂` has a bounded zero-sum of length `≤ 5`. -/
lemma f5_3_dispatch_four {n : ℕ} (S₂ : Fin n → (Fin 2 → ZMod 5))
    (fx fy : Fin 3 ↪ Fin n) (hdisj_xy : Disjoint (Finset.univ.map fx) (Finset.univ.map fy))
    (hx_type : (∀ i, S₂ (fx i) = ![(![(1 : ZMod 5), 1, 1] : Fin 3 → ZMod 5) i, 0]) ∨
               (∀ i, S₂ (fx i) = ![(![(1 : ZMod 5), 1, 2] : Fin 3 → ZMod 5) i, 0]))
    (hy_type : (∀ i, S₂ (fy i) = ![0, (![(1 : ZMod 5), 1, 1] : Fin 3 → ZMod 5) i]) ∨
               (∀ i, S₂ (fy i) = ![0, (![(1 : ZMod 5), 1, 2] : Fin 3 → ZMod 5) i]))
    (ft : Fin 4 ↪ Fin n)
    (hTx : Disjoint (Finset.univ.map ft) (Finset.univ.map fx))
    (hTy : Disjoint (Finset.univ.map ft) (Finset.univ.map fy))
    (hft_nz : ∀ i : Fin 4, S₂ (ft i) 0 ≠ 0 ∧ S₂ (ft i) 1 ≠ 0)
    (hnonconst : ∃ a b : Fin 4, S₂ (ft a) ≠ S₂ (ft b)) :
    HasBoundedZeroSum 5 S₂ := by
  have hcxA : ∀ r : ZMod 5, costA r.val ≤ 4 → ∃ I : Finset (Fin 3), I.card = costA r.val ∧ ∑ i ∈ I, (![(1 : ZMod 5), 1, 1] : Fin 3 → ZMod 5) i = r :=
    fun r hr => exists_sub_costA r (by omega)
  have hcxB : ∀ r : ZMod 5, costB r.val ≤ 4 → ∃ I : Finset (Fin 3), I.card = costB r.val ∧ ∑ i ∈ I, (![(1 : ZMod 5), 1, 2] : Fin 3 → ZMod 5) i = r :=
    fun r _ => exists_sub_costB r
  rcases hx_type with hAx | hBx <;> rcases hy_type with hAy | hBy
  · exact hasBoundedZeroSum_of_four_outside S₂ ![1, 1, 1] ![1, 1, 1] costA costA survAA
      hcxA hcxA survAA_complete check_AA_ok fx fy hdisj_xy hAx hAy ft hTx hTy hft_nz hnonconst
  · exact hasBoundedZeroSum_of_four_outside S₂ ![1, 1, 1] ![1, 1, 2] costA costB survAB
      hcxA hcxB survAB_complete check_AB_ok fx fy hdisj_xy hAx hBy ft hTx hTy hft_nz hnonconst
  · let sw : (Fin 2 → ZMod 5) ≃+ (Fin 2 → ZMod 5) :=
      { toFun := fun w => ![w 1, w 0]
        invFun := fun w => ![w 1, w 0]
        left_inv := fun w => by ext j; fin_cases j <;> rfl
        right_inv := fun w => by ext j; fin_cases j <;> rfl
        map_add' := fun u w => by ext j; fin_cases j <;> rfl }
    rw [← hasBoundedZeroSum_comp_addEquiv sw S₂]
    refine hasBoundedZeroSum_of_four_outside (sw ∘ S₂) ![1, 1, 1] ![1, 1, 2] costA costB survAB
      hcxA hcxB survAB_complete check_AB_ok fy fx hdisj_xy.symm
      (fun i => by change sw (S₂ (fy i)) = _; rw [hAy i]; ext j; fin_cases j <;> rfl)
      (fun i => by change sw (S₂ (fx i)) = _; rw [hBx i]; ext j; fin_cases j <;> rfl)
      ft hTy hTx (fun i => ⟨(hft_nz i).2, (hft_nz i).1⟩)
      (by rcases hnonconst with ⟨a, b, hab⟩; exact ⟨a, b, fun h => hab (sw.injective h)⟩)
  · exact hasBoundedZeroSum_of_four_outside S₂ ![1, 1, 2] ![1, 1, 2] costB costB survBB
      hcxB hcxB survBB_complete check_BB_ok fx fy hdisj_xy hBx hBy ft hTx hTy hft_nz hnonconst

/-- Explicit GL₂(𝔽₅) automorphism mapping two distinct standard lines `stdLines2 k₁, stdLines2 k₂`
to `(1, 0)` and `(0, 1)`. -/
def mkGL2F5 (k₁ k₂ : Fin 6) (hk12 : k₁ ≠ k₂) : (Fin 2 → ZMod 5) ≃+ (Fin 2 → ZMod 5) :=
  let v₁ := stdLines2 k₁
  let v₂ := stdLines2 k₂
  let det := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hdet : det ≠ 0 := stdLines2_det_ne_zero k₁ k₂ hk12
  { toFun := fun w => ![det⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1), det⁻¹ * (-v₁ 1 * w 0 + v₁ 0 * w 1)]
    invFun := fun w => w 0 • v₁ + w 1 • v₂
    left_inv := fun w => by
      ext j; fin_cases j
      · change det⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1) * v₁ 0 + det⁻¹ * (-v₁ 1 * w 0 + v₁ 0 * w 1) * v₂ 0 = w 0
        have : det⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1) * v₁ 0 + det⁻¹ * (-v₁ 1 * w 0 + v₁ 0 * w 1) * v₂ 0 =
            (det⁻¹ * det) * w 0 := by dsimp [det]; ring
        rw [this, inv_mul_cancel₀ hdet, one_mul]
      · change det⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1) * v₁ 1 + det⁻¹ * (-v₁ 1 * w 0 + v₁ 0 * w 1) * v₂ 1 = w 1
        have : det⁻¹ * (v₂ 1 * w 0 - v₂ 0 * w 1) * v₁ 1 + det⁻¹ * (-v₁ 1 * w 0 + v₁ 0 * w 1) * v₂ 1 =
            (det⁻¹ * det) * w 1 := by dsimp [det]; ring
        rw [this, inv_mul_cancel₀ hdet, one_mul]
    right_inv := fun w => by
      ext j; fin_cases j
      · change det⁻¹ * (v₂ 1 * (w 0 * v₁ 0 + w 1 * v₂ 0) - v₂ 0 * (w 0 * v₁ 1 + w 1 * v₂ 1)) = w 0
        have : det⁻¹ * (v₂ 1 * (w 0 * v₁ 0 + w 1 * v₂ 0) - v₂ 0 * (w 0 * v₁ 1 + w 1 * v₂ 1)) =
            (det⁻¹ * det) * w 0 := by dsimp [det]; ring
        rw [this, inv_mul_cancel₀ hdet, one_mul]
      · change det⁻¹ * (-v₁ 1 * (w 0 * v₁ 0 + w 1 * v₂ 0) + v₁ 0 * (w 0 * v₁ 1 + w 1 * v₂ 1)) = w 1
        have : det⁻¹ * (-v₁ 1 * (w 0 * v₁ 0 + w 1 * v₂ 0) + v₁ 0 * (w 0 * v₁ 1 + w 1 * v₂ 1)) =
            (det⁻¹ * det) * w 1 := by dsimp [det]; ring
        rw [this, inv_mul_cancel₀ hdet, one_mul]
    map_add' := fun u w => by ext j; fin_cases j <;> simp <;> ring }

lemma mkGL2F5_smul (k₁ k₂ : Fin 6) (hk12 : k₁ ≠ k₂) (c : ZMod 5) (w : Fin 2 → ZMod 5) :
    mkGL2F5 k₁ k₂ hk12 (c • w) = c • mkGL2F5 k₁ k₂ hk12 w := by
  ext j; fin_cases j <;> simp [mkGL2F5] <;> ring

lemma mkGL2F5_v1 (k₁ k₂ : Fin 6) (hk12 : k₁ ≠ k₂) :
    mkGL2F5 k₁ k₂ hk12 (stdLines2 k₁) = ![1, 0] := by
  let v₁ := stdLines2 k₁; let v₂ := stdLines2 k₂; let det := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hdet : det ≠ 0 := stdLines2_det_ne_zero k₁ k₂ hk12
  ext j; fin_cases j
  · change det⁻¹ * (v₂ 1 * v₁ 0 - v₂ 0 * v₁ 1) = 1
    have : v₂ 1 * v₁ 0 - v₂ 0 * v₁ 1 = det := by dsimp [det]; ring
    rw [this, inv_mul_cancel₀ hdet]
  · change det⁻¹ * (-v₁ 1 * v₁ 0 + v₁ 0 * v₁ 1) = 0; ring

lemma mkGL2F5_v2 (k₁ k₂ : Fin 6) (hk12 : k₁ ≠ k₂) :
    mkGL2F5 k₁ k₂ hk12 (stdLines2 k₂) = ![0, 1] := by
  let v₁ := stdLines2 k₁; let v₂ := stdLines2 k₂; let det := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hdet : det ≠ 0 := stdLines2_det_ne_zero k₁ k₂ hk12
  ext j; fin_cases j
  · change det⁻¹ * (v₂ 1 * v₂ 0 - v₂ 0 * v₂ 1) = 0; ring
  · change det⁻¹ * (-v₁ 1 * v₂ 0 + v₁ 0 * v₂ 1) = 1
    have : -v₁ 1 * v₂ 0 + v₁ 0 * v₂ 1 = det := by dsimp [det]; ring
    rw [this, inv_mul_cancel₀ hdet]

/-- **`f(5, 3) ≤ 11`**: Any sequence over `𝔽_5^2` with NO nonempty zero-sum of length `≤ 5`
and at most `3` terms on every 1D line has length `≤ 11`. -/
lemma f5_3_le_11 {n : ℕ} (S : Fin n → (Fin 2 → ZMod 5))
    (hno : ¬ HasBoundedZeroSum 5 S)
    (hline3 : ∀ k : Fin 6, (Finset.univ.filter (fun i : Fin n => ∃ c : ZMod 5, c ≠ 0 ∧ S i = c • stdLines2 k)).card ≤ 3) :
    n ≤ 11 := by
  by_contra hgt; push Not at hgt
  have hS0 : ∀ i : Fin n, S i ≠ 0 := fun i hi =>
    hno ⟨{i}, Finset.singleton_nonempty i, by simp, by simp [hi]⟩
  obtain ⟨k₀, hk₀⟩ := f5_1_at_most_five_lines S hno
  let fiber : Fin 6 → Finset (Fin n) := fun k =>
    Finset.univ.filter (fun i : Fin n => ∃ c : ZMod 5, c ≠ 0 ∧ S i = c • stdLines2 k)
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ (Finset.univ.erase k₀).biUnion fiber := by
    intro i _
    obtain ⟨k, c, hc, hEq⟩ := exists_stdLine2 (S i) (hS0 i)
    have hkne : k ≠ k₀ := fun h => hk₀ i c hc (h ▸ hEq)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ k⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, c, hc, hEq⟩⟩
  have hsum_ge : 12 ≤ ∑ k ∈ Finset.univ.erase k₀, (fiber k).card := by
    calc 12 ≤ n := hgt
      _ = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
      _ ≤ ((Finset.univ.erase k₀).biUnion fiber).card := Finset.card_le_card hcover
      _ ≤ ∑ k ∈ Finset.univ.erase k₀, (fiber k).card := Finset.card_biUnion_le
  have htwo3 : ∃ k₁ k₂ : Fin 6, k₁ ≠ k₂ ∧ (fiber k₁).card = 3 ∧ (fiber k₂).card = 3 := by
    let big := (Finset.univ.erase k₀).filter (fun k => (fiber k).card = 3)
    have hbig2 : 2 ≤ big.card := by
      by_contra hlt; push Not at hlt
      have hsmall : ∀ k ∈ (Finset.univ.erase k₀) \ big, (fiber k).card ≤ 2 := by
        intro k hk; rw [Finset.mem_sdiff] at hk
        have h3 : (fiber k).card ≤ 3 := hline3 k
        have hne3 : (fiber k).card ≠ 3 := fun h => hk.2 (Finset.mem_filter.mpr ⟨hk.1, h⟩)
        omega
      have hsub : big ⊆ Finset.univ.erase k₀ := Finset.filter_subset _ _
      have hcard_er : (Finset.univ.erase k₀).card = 5 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀)]; rfl
      have h1 : ∑ k ∈ big, (fiber k).card ≤ 3 * big.card := by
        calc _ ≤ ∑ _k ∈ big, 3 := Finset.sum_le_sum fun k _ => hline3 k
          _ = 3 * big.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ k ∈ (Finset.univ.erase k₀) \ big, (fiber k).card ≤ 2 * (5 - big.card) := by
        calc _ ≤ ∑ _k ∈ (Finset.univ.erase k₀) \ big, 2 := Finset.sum_le_sum hsmall
          _ = 2 * ((Finset.univ.erase k₀) \ big).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = 2 * (5 - big.card) := by rw [Finset.card_sdiff_of_subset hsub, hcard_er]
      have hsp := Finset.sum_sdiff hsub (f := fun k => (fiber k).card)
      omega
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < big.card)
    rw [Finset.mem_filter] at hk₁ hk₂
    exact ⟨k₁, k₂, hne, hk₁.2, hk₂.2⟩
  obtain ⟨k₁, k₂, hk12, hcard1, hcard2⟩ := htwo3
  let φ := mkGL2F5 k₁ k₂ hk12
  let S₁ : Fin n → (Fin 2 → ZMod 5) := φ ∘ S
  have hno₁ : ¬ HasBoundedZeroSum 5 S₁ := (hasBoundedZeroSum_comp_addEquiv φ S).not.mpr hno
  let ex : Fin 3 ≃ fiber k₁ := (Fintype.equivFinOfCardEq (by simp [hcard1])).symm
  let ey : Fin 3 ≃ fiber k₂ := (Fintype.equivFinOfCardEq (by simp [hcard2])).symm
  let fx : Fin 3 ↪ Fin n := ⟨fun i => (ex i).val, fun a b h => ex.injective (Subtype.ext h)⟩
  let fy : Fin 3 ↪ Fin n := ⟨fun i => (ey i).val, fun a b h => ey.injective (Subtype.ext h)⟩
  have hdisj_f : Disjoint (fiber k₁) (fiber k₂) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rcases (Finset.mem_filter.mp hi1).2 with ⟨c₁, hc₁, h1⟩
    rcases (Finset.mem_filter.mp hi2).2 with ⟨c₂, hc₂, h2⟩
    exact stdLines2_disj k₁ k₂ hk12 c₁ c₂ hc₁ hc₂ (h1.symm.trans h2)
  have hfx_map : Finset.univ.map fx = fiber k₁ := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, fx]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (ex i).property,
      fun hx => ⟨ex.symm ⟨x, hx⟩, by change (ex (ex.symm ⟨x, hx⟩)).val = x; simp⟩⟩
  have hfy_map : Finset.univ.map fy = fiber k₂ := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, fy]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (ey i).property,
      fun hx => ⟨ey.symm ⟨x, hx⟩, by change (ey (ey.symm ⟨x, hx⟩)).val = x; simp⟩⟩
  have hfx_axis : ∀ i : Fin 3, S₁ (fx i) 0 ≠ 0 ∧ S₁ (fx i) 1 = 0 := by
    intro i; rcases (Finset.mem_filter.mp (ex i).property).2 with ⟨c, hc, hEq⟩
    have h1 : S₁ (fx i) = ![c, 0] := by
      change φ (S (ex i).val) = ![c, 0]; rw [hEq, mkGL2F5_smul, mkGL2F5_v1]; ext j; fin_cases j <;> simp
    rw [h1]; exact ⟨hc, rfl⟩
  have hfy_axis : ∀ i : Fin 3, S₁ (fy i) 0 = 0 ∧ S₁ (fy i) 1 ≠ 0 := by
    intro i; rcases (Finset.mem_filter.mp (ey i).property).2 with ⟨c, hc, hEq⟩
    have h1 : S₁ (fy i) = ![0, c] := by
      change φ (S (ey i).val) = ![0, c]; rw [hEq, mkGL2F5_smul, mkGL2F5_v2]; ext j; fin_cases j <;> simp
    rw [h1]; exact ⟨rfl, hc⟩
  have hno_x : ¬ HasBoundedZeroSum 5 (![S₁ (fx 0) 0, S₁ (fx 1) 0, S₁ (fx 2) 0] : Fin 3 → ZMod 5) := by
    rintro ⟨I, hIne, hIcard, hIsum⟩
    apply hno₁
    refine ⟨I.map fx, hIne.map, by simpa using hIcard, ?_⟩
    rw [Finset.sum_map]; ext c; rw [Finset.sum_apply, Pi.zero_apply]; fin_cases c
    · rw [← hIsum]; exact Finset.sum_congr rfl fun i _ => by fin_cases i <;> rfl
    · exact Finset.sum_eq_zero fun i _ => (hfx_axis i).2
  have hno_y : ¬ HasBoundedZeroSum 5 (![S₁ (fy 0) 1, S₁ (fy 1) 1, S₁ (fy 2) 1] : Fin 3 → ZMod 5) := by
    rintro ⟨I, hIne, hIcard, hIsum⟩
    apply hno₁
    refine ⟨I.map fy, hIne.map, by simpa using hIcard, ?_⟩
    rw [Finset.sum_map]; ext c; rw [Finset.sum_apply, Pi.zero_apply]; fin_cases c
    · exact Finset.sum_eq_zero fun i _ => (hfy_axis i).1
    · rw [← hIsum]; exact Finset.sum_congr rfl fun i _ => by fin_cases i <;> rfl
  obtain ⟨ux, hux, htype_x⟩ := classify_3_f5 _ _ _ (hfx_axis 0).1 (hfx_axis 1).1 (hfx_axis 2).1 hno_x
  obtain ⟨uy, huy, htype_y⟩ := classify_3_f5 _ _ _ (hfy_axis 0).2 (hfy_axis 1).2 (hfy_axis 2).2 hno_y
  let ψ : (Fin 2 → ZMod 5) ≃+ (Fin 2 → ZMod 5) :=
    { toFun := fun w => ![ux * w 0, uy * w 1]
      invFun := fun w => ![ux⁻¹ * w 0, uy⁻¹ * w 1]
      left_inv := fun w => by ext j; fin_cases j <;> simp [← mul_assoc, inv_mul_cancel₀ hux, inv_mul_cancel₀ huy]
      right_inv := fun w => by ext j; fin_cases j <;> simp [← mul_assoc, mul_inv_cancel₀ hux, mul_inv_cancel₀ huy]
      map_add' := fun u w => by ext j; fin_cases j <;> simp [mul_add] }
  let S₂ : Fin n → (Fin 2 → ZMod 5) := ψ ∘ S₁
  have hno₂ : ¬ HasBoundedZeroSum 5 S₂ := (hasBoundedZeroSum_comp_addEquiv ψ S₁).not.mpr hno₁
  let rem : Finset (Fin n) := Finset.univ \ (fiber k₁ ∪ fiber k₂)
  have hrem_card : 6 ≤ rem.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj_f,
        Finset.card_univ, Fintype.card_fin, hcard1, hcard2]; omega
  have hrem_nz : ∀ i ∈ rem, S₂ i 0 ≠ 0 ∧ S₂ i 1 ≠ 0 := by
    intro i hi; rw [Finset.mem_sdiff, Finset.mem_union] at hi
    have hS1_nz0 : S₁ i 0 ≠ 0 := by
      intro h0
      have hS1_1 : S₁ i 1 ≠ 0 := fun h1 => hS0 i (φ.injective (by rw [map_zero]; ext j; fin_cases j <;> assumption))
      apply hi.2; right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, S₁ i 1, hS1_1, φ.injective ?_⟩
      change S₁ i = φ (S₁ i 1 • stdLines2 k₂); rw [mkGL2F5_smul, mkGL2F5_v2]; ext j; fin_cases j <;> simp [h0]
    have hS1_nz1 : S₁ i 1 ≠ 0 := by
      intro h1
      have hS1_0 : S₁ i 0 ≠ 0 := fun h0 => hS0 i (φ.injective (by rw [map_zero]; ext j; fin_cases j <;> assumption))
      apply hi.2; left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, S₁ i 0, hS1_0, φ.injective ?_⟩
      change S₁ i = φ (S₁ i 0 • stdLines2 k₁); rw [mkGL2F5_smul, mkGL2F5_v1]; ext j; fin_cases j <;> simp [h1]
    exact ⟨mul_ne_zero hux hS1_nz0, mul_ne_zero huy hS1_nz1⟩
  -- Pick 4 distinct elements in rem not all equal in S₂
  obtain ⟨u₀, hu₀⟩ : rem.Nonempty := Finset.card_pos.mp (by omega)
  have hsame_le3 : (rem.filter (fun i => S₂ i = S₂ u₀)).card ≤ 3 := by
    obtain ⟨k, c, hc, hEq⟩ := exists_stdLine2 (S u₀) (hS0 u₀)
    have hsub : rem.filter (fun i => S₂ i = S₂ u₀) ⊆ fiber k := fun i hi => by
      rw [Finset.mem_filter] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, c, hc, (φ.injective (ψ.injective hi.2)).trans hEq⟩
    exact (Finset.card_le_card hsub).trans (hline3 k)
  have hdiff_ne : (rem.filter (fun i => S₂ i ≠ S₂ u₀)).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hpart := Finset.card_filter_add_card_filter_not (s := rem) (p := fun i => S₂ i = S₂ u₀)
    rw [hempty, Finset.card_empty, add_zero] at hpart; omega
  obtain ⟨u₁, hu₁⟩ := hdiff_ne; rw [Finset.mem_filter] at hu₁
  have hu01 : u₀ ≠ u₁ := fun h => hu₁.2 (by rw [h])
  let rest := (rem.erase u₀).erase u₁
  have hrest2 : 2 ≤ rest.card := by
    have h1 : (rem.erase u₀).card + 1 = rem.card := Finset.card_erase_add_one hu₀
    have hmem1 : u₁ ∈ rem.erase u₀ := Finset.mem_erase.mpr ⟨hu01.symm, hu₁.1⟩
    have h2 : rest.card + 1 = (rem.erase u₀).card := Finset.card_erase_add_one hmem1
    omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hrest2
  obtain ⟨u₂, hu₂, u₃, hu₃, hu23⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hu2r := Finset.mem_erase.mp (hPsub hu₂); have hu2r' := Finset.mem_erase.mp hu2r.2
  have hu3r := Finset.mem_erase.mp (hPsub hu₃); have hu3r' := Finset.mem_erase.mp hu3r.2
  let ft : Fin 4 ↪ Fin n :=
    ⟨![u₀, u₁, u₂, u₃], fun a b hab => by
      fin_cases a <;> fin_cases b <;> dsimp at hab <;>
        first | rfl | exact absurd hab hu01 | exact absurd hab hu01.symm
              | exact absurd hab hu2r'.1.symm | exact absurd hab hu2r'.1
              | exact absurd hab hu2r.1.symm | exact absurd hab hu2r.1
              | exact absurd hab hu3r'.1.symm | exact absurd hab hu3r'.1
              | exact absurd hab hu3r.1.symm | exact absurd hab hu3r.1
              | exact absurd hab hu23 | exact absurd hab hu23.symm⟩
  have hft_rem : Finset.univ.map ft ⊆ rem := by
    intro x hx; rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    fin_cases i
    · exact hu₀
    · exact hu₁.1
    · exact hu2r'.2
    · exact hu3r'.2
  -- Permute axes so fx', fy' have type A = ![1,1,1] or B = ![1,1,2]
  have hperm_axis : ∀ (a b c : ZMod 5),
      ((a = 1 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 1)) →
      ∃ τ : Equiv.Perm (Fin 3),
        ((![a, b, c] : Fin 3 → ZMod 5) ∘ τ = ![1, 1, 1]) ∨
        ((![a, b, c] : Fin 3 → ZMod 5) ∘ τ = ![1, 1, 2]) := by
    intro a b c h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨Equiv.refl _, Or.inl (by ext i; fin_cases i <;> rfl)⟩
    · exact ⟨Equiv.refl _, Or.inr (by ext i; fin_cases i <;> rfl)⟩
    · exact ⟨Equiv.swap 1 2, Or.inr (by ext i; fin_cases i <;> rfl)⟩
    · exact ⟨Equiv.swap 0 2, Or.inr (by ext i; fin_cases i <;> rfl)⟩
  obtain ⟨τx, hτx⟩ := hperm_axis _ _ _ htype_x
  obtain ⟨τy, hτy⟩ := hperm_axis _ _ _ htype_y
  let fx' : Fin 3 ↪ Fin n := τx.toEmbedding.trans fx
  let fy' : Fin 3 ↪ Fin n := τy.toEmbedding.trans fy
  have hfx'_map : Finset.univ.map fx' = fiber k₁ := by
    rw [← hfx_map]; ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, fx', Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨τx i, hi⟩, fun ⟨j, hj⟩ => ⟨τx.symm j, by simpa using hj⟩⟩
  have hfy'_map : Finset.univ.map fy' = fiber k₂ := by
    rw [← hfy_map]; ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, fy', Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨τy i, hi⟩, fun ⟨j, hj⟩ => ⟨τy.symm j, by simpa using hj⟩⟩
  have hS2_fx' : ∀ bx : Fin 3 → ZMod 5, ((![ux * S₁ (fx 0) 0, ux * S₁ (fx 1) 0, ux * S₁ (fx 2) 0] : Fin 3 → ZMod 5) ∘ τx = bx) →
      ∀ i : Fin 3, S₂ (fx' i) = ![bx i, 0] := by
    intro bx hbx i; have hi := congrArg (fun f : Fin 3 → ZMod 5 => f i) hbx
    ext j; fin_cases j
    · change ux * S₁ (fx (τx i)) 0 = bx i; rw [← hi]
      change ux * S₁ (fx (τx i)) 0 = (![ux * S₁ (fx 0) 0, ux * S₁ (fx 1) 0, ux * S₁ (fx 2) 0] : Fin 3 → ZMod 5) (τx i)
      generalize τx i = k; fin_cases k <;> rfl
    · change uy * S₁ (fx (τx i)) 1 = 0; rw [(hfx_axis (τx i)).2, mul_zero]
  have hS2_fy' : ∀ by_ : Fin 3 → ZMod 5, ((![uy * S₁ (fy 0) 1, uy * S₁ (fy 1) 1, uy * S₁ (fy 2) 1] : Fin 3 → ZMod 5) ∘ τy = by_) →
      ∀ i : Fin 3, S₂ (fy' i) = ![0, by_ i] := by
    intro by_ hby i; have hi := congrArg (fun f : Fin 3 → ZMod 5 => f i) hby
    ext j; fin_cases j
    · change ux * S₁ (fy (τy i)) 0 = 0; rw [(hfy_axis (τy i)).1, mul_zero]
    · change uy * S₁ (fy (τy i)) 1 = by_ i; rw [← hi]
      change uy * S₁ (fy (τy i)) 1 = (![uy * S₁ (fy 0) 1, uy * S₁ (fy 1) 1, uy * S₁ (fy 2) 1] : Fin 3 → ZMod 5) (τy i)
      generalize τy i = k; fin_cases k <;> rfl
  exact hno₂ (f5_3_dispatch_four S₂ fx' fy' (by rw [hfx'_map, hfy'_map]; exact hdisj_f)
    (hτx.imp (hS2_fx' _) (hS2_fx' _)) (hτy.imp (hS2_fy' _) (hS2_fy' _)) ft
    (by rw [hfx'_map]; exact (Finset.disjoint_sdiff.symm.mono_right Finset.subset_union_left).mono_left hft_rem)
    (by rw [hfy'_map]; exact (Finset.disjoint_sdiff.symm.mono_right Finset.subset_union_right).mono_left hft_rem)
    (fun i => hrem_nz (ft i) (hft_rem (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
    ⟨0, 1, Ne.symm hu₁.2⟩)

end F5SqLineCaps

section PlaneAveragingF5Cube

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

lemma plane_f5_bound {n m : ℕ} (S : Fin n → (Fin 3 → ZMod 5))
    (hno : ¬ HasBoundedZeroSum 5 S)
    (hm_line : ∀ v : Fin 3 → ZMod 5, v ≠ 0 →
      (Finset.univ.filter (fun i : Fin n => ∃ c : ZMod 5, c ≠ 0 ∧ S i = c • v)).card ≤ m)
    (w : Fin 3 → ZMod 5) (hw : w ≠ 0) :
    (Finset.univ.filter (fun i : Fin n => ∑ j : Fin 3, w j * S i j = 0)).card ≤
      if m ≤ 2 then 10 else if m ≤ 3 then 11 else 12 := by
  have hk : ∃ k : Fin 3, w k ≠ 0 := by by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨k, hwk⟩ := hk
  let P := Finset.univ.filter (fun i : Fin n => ∑ j : Fin 3, w j * S i j = 0)
  let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (by simp)).symm
  let proj : (Fin 3 → ZMod 5) → (Fin 2 → ZMod 5) := fun x j => x (k.succAbove j)
  let SP : Fin P.card → (Fin 2 → ZMod 5) := fun idx => proj (S (eP idx).val)
  have hnoP : ¬ HasBoundedZeroSum 5 SP := by
    rintro ⟨I, hIne, hIcard, hIsum⟩
    let emb : Fin P.card ↪ Fin n := ⟨fun idx => (eP idx).val, fun a b h => eP.injective (Subtype.ext h)⟩
    apply hno
    refine ⟨I.map emb, hIne.map, by simpa using hIcard, ?_⟩
    rw [Finset.sum_map]
    have hother : ∀ j : Fin 3, j ≠ k → ∑ idx ∈ I, S (eP idx).val j = 0 := by
      intro j hjk; obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
      have hr := congrArg (fun g : Fin 2 → ZMod 5 => g r) hIsum
      simpa [SP, proj] using hr
    have hsum_k : ∑ idx ∈ I, S (eP idx).val k = 0 := by
      have hdot : ∑ idx ∈ I, ∑ j : Fin 3, w j * S (eP idx).val j = 0 :=
        Finset.sum_eq_zero fun idx _ => (Finset.mem_filter.mp (eP idx).property).2
      rw [Finset.sum_comm] at hdot
      rw [Finset.sum_eq_single k] at hdot
      · rw [← Finset.mul_sum] at hdot
        exact (mul_eq_zero.mp hdot).resolve_left hwk
      · intro j _ hjk; rw [← Finset.mul_sum, hother j hjk, mul_zero]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    ext j; rw [Finset.sum_apply, Pi.zero_apply]
    by_cases hjk : j = k
    · rwa [hjk]
    · exact hother j hjk
  have hlineP : ∀ r : Fin 6,
      (Finset.univ.filter (fun idx : Fin P.card => ∃ c : ZMod 5, c ≠ 0 ∧ SP idx = c • stdLines2 r)).card ≤ m := by
    intro r
    by_cases hne : (Finset.univ.filter (fun idx : Fin P.card => ∃ c : ZMod 5, c ≠ 0 ∧ SP idx = c • stdLines2 r)).Nonempty
    · obtain ⟨idx₀, hidx₀⟩ := hne; rw [Finset.mem_filter] at hidx₀
      rcases hidx₀.2 with ⟨c₀, hc₀, hEq₀⟩
      let v : Fin 3 → ZMod 5 := S (eP idx₀).val
      have hv0 : v ≠ 0 := fun h => hno ⟨{(eP idx₀).val}, Finset.singleton_nonempty _, by simp, by simp [v, h]⟩
      have hmap : ∀ idx ∈ Finset.univ.filter (fun idx : Fin P.card => ∃ c : ZMod 5, c ≠ 0 ∧ SP idx = c • stdLines2 r),
          (eP idx).val ∈ Finset.univ.filter (fun i : Fin n => ∃ d : ZMod 5, d ≠ 0 ∧ S i = d • v) := by
        intro idx hidx; rw [Finset.mem_filter] at hidx ⊢
        rcases hidx.2 with ⟨c, hc, hEq⟩
        refine ⟨Finset.mem_univ _, c * c₀⁻¹, mul_ne_zero hc (inv_ne_zero hc₀), ?_⟩
        have hproj_eq : proj (S (eP idx).val) = (c * c₀⁻¹) • proj v := by
          change SP idx = (c * c₀⁻¹) • SP idx₀
          rw [hEq, hEq₀, smul_smul, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]
        have hother : ∀ j : Fin 3, j ≠ k → S (eP idx).val j = (c * c₀⁻¹) * v j := by
          intro j hjk; obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hjk
          simpa [proj] using congrArg (fun g : Fin 2 → ZMod 5 => g a) hproj_eq
        have hdot1 : ∑ j : Fin 3, w j * S (eP idx).val j = 0 := (Finset.mem_filter.mp (eP idx).property).2
        have hdot0 : ∑ j : Fin 3, w j * v j = 0 := (Finset.mem_filter.mp (eP idx₀).property).2
        have hkeq : S (eP idx).val k = (c * c₀⁻¹) * v k := by
          have hdiff : ∑ j : Fin 3, w j * (S (eP idx).val j - (c * c₀⁻¹) * v j) = 0 := by
            have hmul0 : ∑ j : Fin 3, w j * ((c * c₀⁻¹) * v j) = 0 := by
              calc ∑ j : Fin 3, w j * ((c * c₀⁻¹) * v j)
                  = (c * c₀⁻¹) * ∑ j : Fin 3, w j * v j := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                _ = 0 := by rw [hdot0, mul_zero]
            simp only [mul_sub, Finset.sum_sub_distrib, hdot1, hmul0, sub_self]
          rw [Finset.sum_eq_single k] at hdiff
          · exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hwk)
          · intro j _ hjk; rw [hother j hjk, sub_self, mul_zero]
          · intro hk'; exact absurd (Finset.mem_univ k) hk'
        ext j; by_cases hjk : j = k
        · rw [hjk]; exact hkeq
        · exact hother j hjk
      calc (Finset.univ.filter (fun idx : Fin P.card => ∃ c : ZMod 5, c ≠ 0 ∧ SP idx = c • stdLines2 r)).card
          = ((Finset.univ.filter (fun idx : Fin P.card => ∃ c : ZMod 5, c ≠ 0 ∧ SP idx = c • stdLines2 r)).image
              (fun idx => (eP idx).val)).card :=
            (Finset.card_image_of_injective _ (fun a b h => eP.injective (Subtype.ext h))).symm
        _ ≤ (Finset.univ.filter (fun i : Fin n => ∃ d : ZMod 5, d ≠ 0 ∧ S i = d • v)).card :=
            Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
        _ ≤ m := hm_line v hv0
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le m
  split_ifs with hm2 hm3
  · exact f5_2_le_10 SP hnoP (fun r => (hlineP r).trans hm2)
  · exact f5_3_le_11 SP hnoP (fun r => (hlineP r).trans hm3)
  · by_contra hgt; push Not at hgt
    have h13 : 13 ≤ P.card := hgt
    exact hnoP (hasBoundedZeroSum_mono h13 (hasBoundedZeroSum_five_sq (fun i => SP (Fin.castLE h13 i))))

lemma card_orth_f5_cube (v : Fin 3 → ZMod 5) (hv : v ≠ 0) :
    ((Finset.univ.erase (0 : Fin 3 → ZMod 5)).filter (fun w => ∑ j : Fin 3, w j * v j = 0)).card = 24 := by
  have hk : ∃ k : Fin 3, v k ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨k, hvk⟩ := hk
  have h25 : (Finset.univ.filter (fun w : Fin 3 → ZMod 5 => ∑ j : Fin 3, w j * v j = 0)).card = 25 := by
    have hbij : (Finset.univ.filter (fun w : Fin 3 → ZMod 5 => ∑ j : Fin 3, w j * v j = 0)).card =
        (Finset.univ : Finset (Fin 2 → ZMod 5)).card := by
      refine Finset.card_bij (fun w _ => fun a : Fin 2 => w (k.succAbove a)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [Finset.mem_filter] at hw₁ hw₂
        have hother : ∀ j : Fin 3, j ≠ k → w₁ j = w₂ j := by
          intro j hjk; obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hjk
          exact congrArg (fun g => g a) heq
        have hkeq : w₁ k = w₂ k := by
          have hdiff : ∑ j : Fin 3, (w₁ j - w₂ j) * v j = 0 := by
            simp only [sub_mul, Finset.sum_sub_distrib, hw₁.2, hw₂.2, sub_self]
          rw [Finset.sum_eq_single k] at hdiff
          · exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hvk)
          · intro j _ hjk; rw [hother j hjk, sub_self, zero_mul]
          · intro hk'; exact absurd (Finset.mem_univ k) hk'
        ext j; by_cases hjk : j = k
        · rwa [hjk]
        · exact hother j hjk
      · intro u _
        let w : Fin 3 → ZMod 5 := fun j =>
          if hj : j = k then -(v k)⁻¹ * ∑ a : Fin 2, u a * v (k.succAbove a)
          else u (Fin.exists_succAbove_eq hj).choose
        have hw_other : ∀ a : Fin 2, w (k.succAbove a) = u a := by
          intro a; have hne : k.succAbove a ≠ k := Fin.succAbove_ne k a
          simp only [w, hne, ↓reduceDIte]; congr 1
          exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, funext hw_other⟩
        rw [Fin.sum_univ_succAbove _ k]; simp_rw [hw_other]
        have hwk : w k = -(v k)⁻¹ * ∑ a : Fin 2, u a * v (k.succAbove a) := by simp [w]
        rw [hwk]
        have : -(v k)⁻¹ * (∑ a : Fin 2, u a * v (k.succAbove a)) * v k =
            -(∑ a : Fin 2, u a * v (k.succAbove a)) := by
          rw [mul_right_comm, neg_mul, inv_mul_cancel₀ hvk, neg_one_mul]
        rw [this, neg_add_cancel]
    rw [hbij, card_f5_sq]
  have h0mem : (0 : Fin 3 → ZMod 5) ∈ Finset.univ.filter (fun w : Fin 3 → ZMod 5 => ∑ j : Fin 3, w j * v j = 0) := by simp
  have heq : (Finset.univ.erase (0 : Fin 3 → ZMod 5)).filter (fun w => ∑ j : Fin 3, w j * v j = 0) =
      (Finset.univ.filter (fun w : Fin 3 → ZMod 5 => ∑ j : Fin 3, w j * v j = 0)).erase 0 := by
    ext w; simp [Finset.mem_filter, Finset.mem_erase]
  rw [heq]
  have h1 := Finset.card_erase_add_one h0mem
  omega

lemma card_cross_f5_cube (v x : Fin 3 → ZMod 5) (hv : v ≠ 0) (hx : x ≠ 0)
    (hnotline : ∀ c : ZMod 5, c ≠ 0 → x ≠ c • v) :
    ((Finset.univ.erase (0 : Fin 3 → ZMod 5)).filter
      (fun w => ∑ j : Fin 3, w j * v j = 0 ∧ ∑ j : Fin 3, w j * x j = 0)).card = 4 := by
  let u : Fin 3 → ZMod 5 :=
    ![v 1 * x 2 - v 2 * x 1, v 2 * x 0 - v 0 * x 2, v 0 * x 1 - v 1 * x 0]
  have hu_ne : u ≠ 0 := by
    intro h0
    have h0' : v 1 * x 2 - v 2 * x 1 = 0 := congrArg (fun g : Fin 3 → ZMod 5 => g 0) h0
    have h1' : v 2 * x 0 - v 0 * x 2 = 0 := congrArg (fun g : Fin 3 → ZMod 5 => g 1) h0
    have h2' : v 0 * x 1 - v 1 * x 0 = 0 := congrArg (fun g : Fin 3 → ZMod 5 => g 2) h0
    have hk : ∃ k : Fin 3, v k ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    obtain ⟨k, hvk⟩ := hk
    let c : ZMod 5 := x k * (v k)⁻¹
    have hxeq : x = c • v := by
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, c]
      fin_cases k
      · have hv0 : v 0 ≠ 0 := hvk
        fin_cases j
        · change x 0 = x 0 * (v 0)⁻¹ * v 0; rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one]
        · change x 1 = x 0 * (v 0)⁻¹ * v 1; field_simp [hv0]; linear_combination h2'
        · change x 2 = x 0 * (v 0)⁻¹ * v 2; field_simp [hv0]; linear_combination -h1'
      · have hv1 : v 1 ≠ 0 := hvk
        fin_cases j
        · change x 0 = x 1 * (v 1)⁻¹ * v 0; field_simp [hv1]; linear_combination -h2'
        · change x 1 = x 1 * (v 1)⁻¹ * v 1; rw [mul_assoc, inv_mul_cancel₀ hv1, mul_one]
        · change x 2 = x 1 * (v 1)⁻¹ * v 2; field_simp [hv1]; linear_combination h0'
      · have hv2 : v 2 ≠ 0 := hvk
        fin_cases j
        · change x 0 = x 2 * (v 2)⁻¹ * v 0; field_simp [hv2]; linear_combination h1'
        · change x 1 = x 2 * (v 2)⁻¹ * v 1; field_simp [hv2]; linear_combination -h0'
        · change x 2 = x 2 * (v 2)⁻¹ * v 2; rw [mul_assoc, inv_mul_cancel₀ hv2, mul_one]
    have hc0 : c ≠ 0 := fun hc => hx (by rw [hxeq, hc, zero_smul])
    exact hnotline c hc0 hxeq
  have huv : ∑ j : Fin 3, u j * v j = 0 := by rw [Fin.sum_univ_three]; dsimp [u]; ring
  have hux : ∑ j : Fin 3, u j * x j = 0 := by rw [Fin.sum_univ_three]; dsimp [u]; ring
  have hspan : ∀ w : Fin 3 → ZMod 5,
      (∑ j : Fin 3, w j * v j = 0) → (∑ j : Fin 3, w j * x j = 0) → ∃ c : ZMod 5, w = c • u := by
    intro w hwv hwx
    rw [Fin.sum_univ_three] at hwv hwx
    have hk : ∃ k : Fin 3, u k ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
    obtain ⟨k, huk⟩ := hk
    refine ⟨w k * (u k)⁻¹, ?_⟩
    ext j
    simp only [Pi.smul_apply, smul_eq_mul]
    fin_cases k
    · have huk' : v 1 * x 2 - v 2 * x 1 ≠ 0 := huk
      have hu0 : u 0 ≠ 0 := huk
      fin_cases j
      · change w 0 = w 0 * (u 0)⁻¹ * u 0; rw [mul_assoc, inv_mul_cancel₀ hu0, mul_one]
      · change w 1 = w 0 * (v 1 * x 2 - v 2 * x 1)⁻¹ * (v 2 * x 0 - v 0 * x 2)
        field_simp [huk']; linear_combination x 2 * hwv - v 2 * hwx
      · change w 2 = w 0 * (v 1 * x 2 - v 2 * x 1)⁻¹ * (v 0 * x 1 - v 1 * x 0)
        field_simp [huk']; linear_combination -x 1 * hwv + v 1 * hwx
    · have huk' : v 2 * x 0 - v 0 * x 2 ≠ 0 := huk
      have hu1 : u 1 ≠ 0 := huk
      fin_cases j
      · change w 0 = w 1 * (v 2 * x 0 - v 0 * x 2)⁻¹ * (v 1 * x 2 - v 2 * x 1)
        field_simp [huk']; linear_combination -x 2 * hwv + v 2 * hwx
      · change w 1 = w 1 * (u 1)⁻¹ * u 1; rw [mul_assoc, inv_mul_cancel₀ hu1, mul_one]
      · change w 2 = w 1 * (v 2 * x 0 - v 0 * x 2)⁻¹ * (v 0 * x 1 - v 1 * x 0)
        field_simp [huk']; linear_combination x 0 * hwv - v 0 * hwx
    · have huk' : v 0 * x 1 - v 1 * x 0 ≠ 0 := huk
      have hu2 : u 2 ≠ 0 := huk
      fin_cases j
      · change w 0 = w 2 * (v 0 * x 1 - v 1 * x 0)⁻¹ * (v 1 * x 2 - v 2 * x 1)
        field_simp [huk']; linear_combination x 1 * hwv - v 1 * hwx
      · change w 1 = w 2 * (v 0 * x 1 - v 1 * x 0)⁻¹ * (v 2 * x 0 - v 0 * x 2)
        field_simp [huk']; linear_combination -x 0 * hwv + v 0 * hwx
      · change w 2 = w 2 * (u 2)⁻¹ * u 2; rw [mul_assoc, inv_mul_cancel₀ hu2, mul_one]
  have hset_eq :
      (Finset.univ.erase (0 : Fin 3 → ZMod 5)).filter
        (fun w => ∑ j : Fin 3, w j * v j = 0 ∧ ∑ j : Fin 3, w j * x j = 0) =
      (Finset.univ.erase (0 : ZMod 5)).image (fun c : ZMod 5 => c • u) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    constructor
    · rintro ⟨hw0, hwv, hwx⟩
      obtain ⟨c, rfl⟩ := hspan w hwv hwx
      exact ⟨c, fun hc => hw0 (by rw [hc, zero_smul]), rfl⟩
    · rintro ⟨c, hc0, rfl⟩
      refine ⟨smul_ne_zero hc0 hu_ne, ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, huv, mul_zero]
      · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hux, mul_zero]
  rw [hset_eq, Finset.card_image_of_injective _ (fun a b h => by
    have : (a - b) • u = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hu_ne)), card_erase_zero_zmod5]

/-- **Lemma 8 (Self-Contained `η(C_5^3) ≤ 53`)**:
Every sequence of length `53` over `C_5^3` has a nonempty zero-sum subsequence of length `≤ 5`. -/
theorem etaConstant_five_cube_le_53 :
    etaConstant 5 (Fin 3 → ZMod 5) ≤ 53 := by
  apply sLeConstant_le_of_forall
  intro S
  by_contra hno
  have hS0 : ∀ i : Fin 53, S i ≠ 0 := fun i hi =>
    hno ⟨{i}, Finset.singleton_nonempty i, by simp, by simp [hi]⟩
  let cnt : (Fin 3 → ZMod 5) → ℕ := fun v =>
    (Finset.univ.filter (fun i : Fin 53 => ∃ c : ZMod 5, c ≠ 0 ∧ S i = c • v)).card
  have hcnt_le4 : ∀ v : Fin 3 → ZMod 5, v ≠ 0 → cnt v ≤ 4 := by
    intro v hv
    by_contra hgt; push Not at hgt
    have hge5 : 5 ≤ cnt v := by omega
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hge5
    let e : Fin 5 ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
    have hcoeff : ∀ k : Fin 5, ∃ c : ZMod 5, c ≠ 0 ∧ S (e k).val = c • v := fun k =>
      (Finset.mem_filter.mp (hIsub (e k).property)).2
    choose c _ hcEq using hcoeff
    have hD1 : Constant53.davenportConstant (Fin 1 → ZMod 5) ≤ 5 := by
      have h := davenportConstant_prime_pow_rank_le 5 1 1; simp only [pow_one] at h; exact h
    obtain ⟨J, hJne, hJsum⟩ :=
      hasZeroSum_of_davenportConstant_le (G := Fin 1 → ZMod 5) hD1 (fun k _ => c k)
    have hJsum0 : ∑ k ∈ J, c k = 0 := by
      have := congrArg (fun g : Fin 1 → ZMod 5 => g 0) hJsum
      simpa [Finset.sum_apply] using this
    let emb : Fin 5 ↪ Fin 53 := ⟨fun k => (e k).val, fun a b h => e.injective (Subtype.ext h)⟩
    apply hno
    refine ⟨J.map emb, hJne.map, ?_, ?_⟩
    · rw [Finset.card_map]; have := Finset.card_le_univ J; simpa using this
    · rw [Finset.sum_map]
      have hEq : ∑ k ∈ J, S (emb k) = ∑ k ∈ J, c k • v := Finset.sum_congr rfl fun k _ => hcEq k
      rw [hEq, ← Finset.sum_smul, hJsum0, zero_smul]
  have hne_nz : (Finset.univ.erase (0 : Fin 3 → ZMod 5)).Nonempty :=
    ⟨S 0, Finset.mem_erase.mpr ⟨hS0 0, Finset.mem_univ _⟩⟩
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := Finset.exists_max_image _ cnt hne_nz
  have hv₀ : v₀ ≠ 0 := (Finset.mem_erase.mp hv₀_mem).1
  set m := cnt v₀
  have hm_le4 : m ≤ 4 := hcnt_le4 v₀ hv₀
  have hm_ge1 : 1 ≤ m := by
    have h0mem : S 0 ∈ Finset.univ.erase (0 : Fin 3 → ZMod 5) :=
      Finset.mem_erase.mpr ⟨hS0 0, Finset.mem_univ _⟩
    have hcnt0 : 1 ≤ cnt (S 0) :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, 1, one_ne_zero, by simp⟩⟩
    exact hcnt0.trans (hv₀_max (S 0) h0mem)
  have hm_line : ∀ v : Fin 3 → ZMod 5, v ≠ 0 → cnt v ≤ m := fun v hv =>
    hv₀_max v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  by_cases hm1 : m = 1
  · have htot : ∑ v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 5), cnt v = 212 := by
      simp_rw [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin 53,
          ∑ v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 5),
            (if ∃ c : ZMod 5, c ≠ 0 ∧ S i = c • v then 1 else 0) = 4 := by
        intro i; rw [← Finset.card_filter]
        have hset : (Finset.univ.erase (0 : Fin 3 → ZMod 5)).filter
            (fun v => ∃ c : ZMod 5, c ≠ 0 ∧ S i = c • v) =
            (Finset.univ.erase (0 : ZMod 5)).image (fun d : ZMod 5 => d • S i) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
          constructor
          · rintro ⟨_, c, hc, hEq⟩
            exact ⟨c⁻¹, inv_ne_zero hc, by rw [hEq, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
          · rintro ⟨d, hd, rfl⟩
            exact ⟨smul_ne_zero hd (hS0 i), d⁻¹, inv_ne_zero hd, by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]⟩
        rw [hset, Finset.card_image_of_injective _ (fun a b h => by
          have : (a - b) • S i = 0 := by rw [sub_smul, h, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right (hS0 i))), card_erase_zero_zmod5]
      rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rfl
    have hub : ∑ v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 5), cnt v ≤ 124 := by
      calc _ ≤ ∑ _v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 5), 1 :=
            Finset.sum_le_sum fun v hv => by rw [← hm1]; exact hv₀_max v hv
        _ = 124 := by rw [Finset.sum_const, card_erase_zero_f5_cube]; rfl
    omega
  · let W := (Finset.univ.erase (0 : Fin 3 → ZMod 5)).filter (fun w => ∑ j : Fin 3, w j * v₀ j = 0)
    let L0 := Finset.univ.filter (fun i : Fin 53 => ∃ c : ZMod 5, c ≠ 0 ∧ S i = c • v₀)
    let Out := Finset.univ \ L0
    have hOut_card : Out.card = 53 - m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ L0), Finset.card_univ, Fintype.card_fin]
    have hdouble : ∑ w ∈ W, (Out.filter (fun i => ∑ j : Fin 3, w j * S i j = 0)).card = 4 * (53 - m) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ i ∈ Out,
          ∑ w ∈ W, (if ∑ j : Fin 3, w j * S i j = 0 then 1 else 0) = 4 := by
        intro i hi; rw [← Finset.card_filter, Finset.filter_filter]
        have hnotline : ∀ c : ZMod 5, c ≠ 0 → S i ≠ c • v₀ := by
          intro c hc hEq; rw [Finset.mem_sdiff] at hi
          exact hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, c, hc, hEq⟩)
        exact card_cross_f5_cube v₀ (S i) hv₀ (hS0 i) hnotline
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hOut_card, smul_eq_mul, mul_comm]
    have hle8 : ∀ w ∈ W, (Out.filter (fun i => ∑ j : Fin 3, w j * S i j = 0)).card ≤ 8 := by
      intro w hw; rw [Finset.mem_filter, Finset.mem_erase] at hw
      have hPw := plane_f5_bound S hno hm_line w hw.1.1
      have hL0_sub : L0 ⊆ Finset.univ.filter (fun i : Fin 53 => ∑ j : Fin 3, w j * S i j = 0) := by
        intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨c, _, hEq⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        rw [hEq]
        calc ∑ j : Fin 3, w j * (c • v₀) j
            = c * ∑ j : Fin 3, w j * v₀ j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [smul_eq_mul]; ring
          _ = 0 := by rw [hw.2, mul_zero]
      have hdiff_eq : Out.filter (fun i => ∑ j : Fin 3, w j * S i j = 0) =
          (Finset.univ.filter (fun i : Fin 53 => ∑ j : Fin 3, w j * S i j = 0)) \ L0 := by
        ext i; simp [Out, Finset.mem_filter, Finset.mem_sdiff]; tauto
      have hL0_card : L0.card = m := rfl
      rw [hdiff_eq, Finset.card_sdiff_of_subset hL0_sub, hL0_card]
      have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hm_cases with hm2 | hm3 | hm4
      · simp only [hm2, Nat.reduceLeDiff, ↓reduceIte] at hPw; omega
      · simp only [hm3, show ¬ (3 ≤ 2) by omega, Nat.reduceLeDiff, ↓reduceIte] at hPw; omega
      · simp only [hm4, show ¬ (4 ≤ 2) by omega, show ¬ (4 ≤ 3) by omega, ↓reduceIte] at hPw; omega
    have hub : ∑ w ∈ W, (Out.filter (fun i => ∑ j : Fin 3, w j * S i j = 0)).card ≤ 192 := by
      calc _ ≤ ∑ _w ∈ W, 8 := Finset.sum_le_sum hle8
        _ = W.card * 8 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 192 := by rw [card_orth_f5_cube v₀ hv₀]
    omega

end PlaneAveragingF5Cube

end DavenportC53
