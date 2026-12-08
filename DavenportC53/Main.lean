import DavenportC53.Defs
import DavenportC53.GroupRingOlson
import DavenportC53.FreezeSchmid
import DavenportC53.DoubleDavenport
import DavenportC53.HanZhang
import DavenportC53.SmallPrimes
import DavenportC53.EtaFive
import DavenportC53.Telescoping

/-!
# Main Theorems for `C_{53}` (`Constant53.C53`)

This module collects the headline unconditional and parametric upper bounds on
$$C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1},$$
aligned verbatim with `google-deepmind/formal-conjectures` PR #9075 (`Constant53.C53`)
and `teorth/optimizationproblems` `constants/53a.md`.

All theorems compile with zero `sorry`, zero custom axioms, zero `native_decide`,
and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Constant53

/-- Lower bound: `3 ≤ C53` (matches `formal-conjectures#9075` `Constant53.c53_lower_bound`). -/
theorem c53_lower_bound : (3 : ℝ) ≤ C53 :=
  DavenportC53.C53_ge_three

/-- **Headline Unconditional Zero-External-Axiom Bound (Phase 2)**:
`C53 ≤ 56 / 17` (`≈ 3.29411765 < 471 / 142 < 7 / 2 < 4`), proved completely from first principles
using Olson's theorem, Freeze–Schmid Prop. 3.1, Zhao's generalized `D_2`, BSP Lemma 2.1,
the `J^2`-factor polynomial-ring interpolation theorem (Lemma 6'), and the self-contained
`η(C_5^3) ≤ 53` bound (Lemma 8). -/
theorem c53_le_56_div_17 : C53 ≤ 56 / 17 :=
  DavenportC53.C53_le_56_div_17_of_eta53 DavenportC53.etaConstant_five_cube_le_53

/-- **Pure-Algebraic Zero-External-Axiom Bound (Phase 2, zero finite searches)**:
`C53 ≤ 115 / 34` (`≈ 3.38235294`). -/
theorem c53_le_115_div_34 : C53 ≤ 115 / 34 :=
  DavenportC53.C53_le_115_div_34

/-- **Phase-1 Zero-External-Axiom Milestone Bound**:
`C53 ≤ 58 / 17` (`≈ 3.41176471 < 7 / 2`). -/
theorem c53_le_58_div_17 : C53 ≤ 58 / 17 :=
  DavenportC53.C53_le_58_div_17

/-- Solves `formal-conjectures#9075` `Constant53.c53_upper_bound`: `C53 ≤ 4`. -/
theorem c53_upper_bound : C53 ≤ 4 :=
  c53_le_56_div_17.trans (by norm_num)

/-- **Parametric Main Bound (Phase 2)**:
Assuming `η(C_5^3) ≤ 33` (Gao–Hou–Schmid–Thangadurai 2007), `C53 ≤ 233 / 71` (`≈ 3.28169014`). -/
theorem c53_le_233_div_71_of_eta5_le_33
    (hη33 : DavenportC53.etaConstant 5 (Fin 3 → ZMod 5) ≤ 33) :
    C53 ≤ 233 / 71 :=
  DavenportC53.C53_le_233_div_71_of_eta33 hη33

/-- **Parametric Phase-1 Bound**:
Assuming `η(C_5^3) ≤ 33`, `C53 ≤ 471 / 142` (`≈ 3.31690141`). -/
theorem c53_le_471_div_142_of_eta5_le_33
    (hη33 : DavenportC53.etaConstant 5 (Fin 3 → ZMod 5) ≤ 33) :
    C53 ≤ 471 / 142 :=
  DavenportC53.C53_le_471_div_142_of_eta33 hη33

/-- **Generic Parametric Hook for Future `p = 5` Improvements**:
Any proof of `∀ k ≥ 13, D_k(C_5^3) ≤ 5 * k + A5` (with `A5 ≤ 22`) immediately yields
`C53 ≤ max (233 / 71) ((94 + A5) / 34)`. -/
theorem c53_le_of_A5 (A5 : ℕ) (hA5 : A5 ≤ 22)
    (h5 : ∀ k, 13 ≤ k → DavenportC53.kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + A5) :
    C53 ≤ max (233 / 71 : ℝ) ((94 + (A5 : ℝ)) / 34) :=
  DavenportC53.C53_le_of_A5 A5 hA5 h5

/-- Explicit API-bridge theorem confirming exact definitional equality between `Constant53.C53`
and the `sSup` expression from `google-deepmind/formal-conjectures` PR #9075 (`53a.lean`). -/
theorem c53_def_bridge :
    C53 = sSup {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n),
      r = letI : NeZero n := ⟨by omega⟩
          (((sInf {l : ℕ | ∀ S : Fin l → (Fin 3 → ZMod n),
              ∃ I : Finset (Fin l), I.Nonempty ∧ ∑ i ∈ I, S i = 0} : ℕ) : ℝ) - 1) / ((n : ℝ) - 1)} :=
  rfl

end Constant53
