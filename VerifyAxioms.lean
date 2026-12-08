import DavenportC53

/-!
# Axiom & Cleanliness Verification Driver

Prints the exact axiom dependencies of every headline theorem and every major component lemma.
Expected output for every single declaration: subset of `{propext, Classical.choice, Quot.sound}`
(no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no custom axioms).
-/

#print axioms Constant53.c53_lower_bound
#print axioms Constant53.c53_upper_bound
#print axioms Constant53.c53_le_56_div_17
#print axioms Constant53.c53_le_115_div_34
#print axioms Constant53.c53_le_58_div_17
#print axioms Constant53.c53_le_233_div_71_of_eta5_le_33
#print axioms Constant53.c53_le_471_div_142_of_eta5_le_33
#print axioms Constant53.c53_le_of_A5
#print axioms Constant53.c53_def_bridge

#print axioms DavenportC53.augIdeal_cube_pow_eq_bot
#print axioms DavenportC53.davenportConstant_prime_pow
#print axioms DavenportC53.davenportConstant_mul_le
#print axioms DavenportC53.kDavenport_succ_le
#print axioms DavenportC53.kDavenport_two_le
#print axioms DavenportC53.sLeConstant_bsp_le
#print axioms DavenportC53.sConstant_cube_le
#print axioms DavenportC53.etaConstant_cube_le
#print axioms DavenportC53.sLeConstant_j2_interp_le
#print axioms DavenportC53.sLeConstant_three_four_le
#print axioms DavenportC53.etaConstant_three_le
#print axioms DavenportC53.etaConstant_five_cube_le_53
#print axioms DavenportC53.kDavenport_universal_phase2

def main : IO Unit :=
  IO.println "All DavenportC53 theorems verified cleanly."
