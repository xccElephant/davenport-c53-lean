# Sharpened Upper Bounds for the Davenport Constant $C_{53}$ of $C_n^3$: A Machine-Verified Proof of $C_{53} \le 56/17$

**Author:** Chucheng Xiang (`xcc2020@mail.ustc.edu.cn`, ORCID: [`0009-0000-3310-5528`](https://orcid.org/0009-0000-3310-5528))  
**Preprint:** [`paper/paper.pdf`](paper/paper.pdf) ([LaTeX source](paper/paper.tex)) · [`aiXiv:2612.03140`](https://aixiv.online/abs/2612.03140)  
**Zenodo DOI:** [`10.5281/zenodo.25004522`](https://doi.org/10.5281/zenodo.25004522) (Concept DOI: [`10.5281/zenodo.25004521`](https://doi.org/10.5281/zenodo.25004521), [Record `25004522`](https://zenodo.org/records/25004522))  
**Repository:** `https://github.com/xccElephant/davenport-c53-lean`  
**Toolchain:** Lean `v4.33.1` (`leanprover/lean4:v4.33.1`) + Mathlib `v4.33.1` (`0df444a360ea`)

---

## Overview and Headline Machine-Verified Theorems

Let $D(G)$ denote the Davenport constant of a finite abelian group $G$, and let
$$C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1}$$
be the maximal normalized Davenport constant among the rank-three homogeneous groups $C_n^3 = (\mathbb{Z}/n\mathbb{Z})^3$ (Problem `53a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/53a.html), formalized in [`google-deepmind/formal-conjectures#9075`](https://github.com/google-deepmind/formal-conjectures/pull/9075)). While $D(C_n^3) = 3n - 2$ ($C_{53} = 3$) is conjectured for all $n \ge 2$, the previous best uniform upper bound was $C_{53} \le 4$ (Grinsztajn, May 2026), improving Zakarczemny's $C_{53} \le 20369$ (2019).

This repository provides a **complete, standalone, zero-sorry, zero-custom-axiom, zero-`native_decide`** Lean 4.33.1 + Mathlib formalization (`6,958` lines across `11` `.lean` files, clean rebuild in `~89s`) establishing the following theorems verbatim against `Constant53.C53`:

| Theorem (`DavenportC53/Main.lean`) | Statement | Decimal | Tier / Dependencies | Gap $[3,4]$ Cut |
| --- | --- | --- | --- | ---: |
| `Constant53.c53_le_56_div_17` | `C53 ≤ 56 / 17` | `≤ 3.29411765` | **Unconditional, 0 external axioms** (kernel `decide` for $\eta(C_5^3) \le 53$) | **70.6%** |
| `Constant53.c53_le_115_div_34` | `C53 ≤ 115 / 34` | `≤ 3.38235294` | **Unconditional, pure algebraic** (0 external axioms, 0 finite searches) | **61.8%** |
| `Constant53.c53_le_58_div_17` | `C53 ≤ 58 / 17` | `≤ 3.41176471` | **Unconditional** (Phase-1 milestone) | 58.8% |
| `Constant53.c53_upper_bound` | `C53 ≤ 4` | `≤ 4.00000000` | **Unconditional** (closes `formal-conjectures#9075`) | baseline |
| `Constant53.c53_lower_bound` | `(3 : ℝ) ≤ C53` | `≥ 3.00000000` | **Unconditional** (closes `formal-conjectures#9075`) | --- |
| `Constant53.c53_le_233_div_71_of_eta5_le_33` | `η(C_5^3) ≤ 33 → C53 ≤ 233 / 71` | `≤ 3.28169014` | **Parametric** (given GHST07 $\eta(C_5^3) \le 33$) | **71.8%** |
| `Constant53.c53_le_471_div_142_of_eta5_le_33` | `η(C_5^3) ≤ 33 → C53 ≤ 471 / 142` | `≤ 3.31690141` | **Parametric** (Phase-1 milestone) | 68.3% |
| `Constant53.c53_le_of_A5` | `∀ A5 ≤ 22, (∀ k ≥ 13, D_k(C_5^3) ≤ 5k + A5) → C53 ≤ max (233/71) ((94+A5)/34)` | Parametric | **Modular drop-in hook** for any future $p = 5$ improvement | --- |
| `Constant53.c53_def_bridge` | `C53 = sSup {r : ℝ \| ...}` (`rfl`) | Exact | **Definitional (`rfl`) API bridge** to `formal-conjectures#9075` | --- |

---

## Key Mathematical Ingredients

1. **$J^2$-Factor Polynomial-Ring Interpolation (`DavenportC53/HanZhang.lean`)**: Tightening the Han–Zhang linear polynomial method from $J^{3p} = 0$ to $J^{3p-2} = 0$ in `AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)` yields $s(C_p^3) \le 20p - 31$, $\eta(C_p^3) \le 19p - 30$, and for every prime $p \ge 3$ and $0 \le r \le (p-3)/2$,
   $$s_{\le p+r}(C_p^3) \le 19p - 30 - 8r$$
   (with an explicit affine-hyperplane fallback via $s(C_p^2) \le 6p - 5$).
2. **Closed-Form Multi-Zero-Sum Bound (`DavenportC53/DoubleDavenport.lean`, `SmallPrimes.lean`)**: Combining a self-contained Chu–Vandermonde proof of $D_2(C_p^3) \le (9p-5)/2$ ($p \ge 5$) and Bhowmik–Schlage-Puchta's $s_{\le (3p-1)/2}(C_p^3) \le 6p - 3$ ($p \ge 3$; correcting the typographical slip $\frac{3(p-1)}{2} \mapsto \frac{3p-1}{2}$ in BSP Lemma 2.3) with three explicit interpolation steps $r_2 = \lfloor(p-6)/3\rfloor$, $r_3 = \lfloor(5p-27)/27\rfloor$, $r_4 = \lfloor(p-7)/18\rfloor$ gives
   $$D_k(C_p^3) \le p k + \left\lfloor \frac{355p - 507}{54} \right\rfloor \le p k + \frac{355}{54}(p - 1) \qquad (\forall \text{ prime } p \ge 7,\ \forall k \ge 12).$$
3. **Self-Contained $\eta(C_5^3) \le 53$ (`DavenportC53/EtaFive.lean`)**: Proved from scratch via Olson's 5-line $\eta(C_5^2) \le 13$, $\mathrm{GL}_2(\mathbb{F}_5)$-reduced $f(5,1) \le 5$ ($256$ tuples) $\implies f(5,2) \le 10$, exact 5-entry cost-table verification of $f(5,3) \le 11$ ($920$ non-constant sorted 4-tuples across `B+B`, `A+B`, `A+A` checked via pure kernel `decide`), and plane averaging in $\mathbb{F}_5^3$.
4. **One-Line Telescoping Invariant & 7-Case Global Proof (`DavenportC53/Telescoping.lean`)**: Maintaining $D(C_m^3) \le \alpha m - C$ inductively across all prime-peeling steps yields a complete 7-case proof over every integer $n \ge 2$.

---

## Independent Verification (~90 Seconds)

Requires [`elan`](https://github.com/leanprover/elan) and Python 3 (stdlib only):

```bash
# 1. Verify file integrity and source hygiene (zero sorry/admit/custom axiom/native_decide):
sha256sum -c SHA256SUMS.txt
python3 scripts/audit_hygiene.py

# 2. Fetch prebuilt Mathlib v4.33.1 oleans and build all 11 Lean modules (~89s clean):
lake exe cache get
lake build DavenportC53 VerifyAxioms

# 3. Audit exact kernel axioms across all 22 core declarations:
lake env lean VerifyAxioms.lean | tee axioms.log
python3 scripts/audit_hygiene.py --check-axioms axioms.log
```

**Expected axiom audit result:** Every one of the 22 declarations in `VerifyAxioms.lean` depends strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).

---

## Modular File Inventory & SHA-256 Checksums

| File | Lines | Role | SHA-256 |
| --- | ---: | --- | --- |
| `DavenportC53/Defs.lean` | 478 | Verbatim `Constant53` API, zero-sum constants, lower bound $3n - 2$ | `61cc85eff44aab814be68d80c8a76709eb9b2d0a8392aa92a706182532ea9baf` |
| `DavenportC53/GroupRingOlson.lean` | 624 | Group-ring nilpotence $J^{r(p^a-1)+1} = \bot$ & Olson's theorem | `e2ba19c407e54aeb470af4c2a6d72f0e1f1217ed299c17b61572a9dcf2805f98` |
| `DavenportC53/FreezeSchmid.lean` | 391 | Inductive method & Freeze–Schmid Prop. 3.1 | `defbb78ca6f7f4cd727b1e9e038a8ec060f1661f0048dcd0121c8b6e76706f46` |
| `DavenportC53/DoubleDavenport.lean` | 801 | Chu–Vandermonde $D_2(C_p^3) \le (9p-5)/2$ & BSP Lemma 2.1 | `d9947a800618c81b4e65ee16ba4d8dff1a08af17202e2558cfe0be317838be29` |
| `DavenportC53/HanZhang.lean` | 1,415 | Sharpened Han–Zhang & $J^2$-factor interpolation (Lemma 6') | `36518ffc91b937062bf878f263a23fae982c8692defad1cdd1f390f705b1023e` |
| `DavenportC53/SmallPrimes.lean` | 920 | $p \in \{2,3,5,7,11,13\}$ & 3-step universal $D_k(C_p^3)$ bound | `2bdbe9070c4773b9a7dbbda6834c07efcb781b689be229d01a3f4c57c579080c` |
| `DavenportC53/EtaFive.lean` | 1,369 | Self-contained $\eta(C_5^3) \le 53$ (kernel `decide` on $256 + 920$ tuples) | `1775851b313953ec115d815353c7ae3d528112a6e240f483a1a88a5bd894fd5e` |
| `DavenportC53/Telescoping.lean` | 834 | 1-line telescoping invariant & complete 7-case split over all $n \ge 2$ | `3f393dbd18ed835027ab387aee4ce942b54f9fcce61d90995cb4f8a46289ca8a` |
| `DavenportC53/Main.lean` | 81 | Public `Constant53` exports + `rfl` bridge `c53_def_bridge` | `cf663413300b8afcc93074a342b3ccc6364fa392aa07e35b6cf3306a550a04c8` |
| `DavenportC53.lean` | 9 | Root library module | `459943f922eea9bf6577aee05a864317f58c544197558d32c40524fee05011cf` |
| `VerifyAxioms.lean` | 36 | `#print axioms` driver across all 22 core theorems/lemmas | `ddc5e9f1d8623b5201b0d869d08eba2bc1c19d48b8c69b4aaa8bae902ae893fa` |
| `scripts/audit_hygiene.py` | --- | Pure-stdlib source hygiene & `#print axioms` checker | `bec6c765e40e839ea204d1da4be74554b8a21feff3f351f0ad206d308f68c87b` |
| `paper/paper.tex` | --- | Self-contained LaTeX preprint source | `21f8a28b03b422d24a9233630976a6d4a229da2d24e6f73f7d49eb6c82c80d8c` |
| `paper/paper.pdf` | --- | Compiled 19-page preprint PDF | `fb7530a3370fc550683970d4729b908986c5206041c2c360beb4f0eaa728f2b3` |

*(Total Lean source: `6,958` lines across `11` `.lean` files.)*

---

## Provenance and AI-Assistance Disclosure

AI-assisted mathematical reasoning and formal-verification tools assisted with proof exploration, parameter optimization, Lean 4 formalization, and manuscript preparation under the direction and review of Chucheng Xiang. No mathematical claim rests on any AI system: every theorem and component lemma is independently verified end to end by the Lean 4.33.1 kernel against Mathlib v4.33.1 using only the three standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, and zero `native_decide`.

## Citation

See [`CITATION.cff`](CITATION.cff) or cite:

```bibtex
@misc{xiang2026davenportc53,
  author       = {Xiang, Chucheng},
  title        = {Sharpened Upper Bounds for the Davenport Constant $C_{53}$ of $C_n^3$: A Machine-Verified Proof of $C_{53} \le 56/17$},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/xccElephant/davenport-c53-lean}},
  doi          = {10.5281/zenodo.25004522},
  note         = {Preprint and Lean 4.33.1 + Mathlib formalization, v1.0.0; aiXiv:2612.03140}
}
```

## License

Released under the [MIT License](LICENSE).
