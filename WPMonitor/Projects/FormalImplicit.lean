import VersoBlueprint
import WPFormalization.Analysis.FormalImplicitConstruction
import WPFormalization.External.AnalyticImplicit
import WPFormalization.Analysis.FormalAnalyticInverse

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-FORMAL-IMPLICIT · General formal implicit systems" =>

The exact algebraic subgoal is S2-FORMAL-IMPLICIT. The original GEN-ANALYTIC-IFT
requires analytic convergence of a supplied formal branch, which is now proved via exact Taylor identification.

:::definition "s2:ift:substitution" (lean := "WP.substitutionCoeff")
Use the original finite coefficient substitution for real multivariate power series.
No alternate composition or positivity convention replaces the original target.
:::

:::theorem "s2:ift:unique" (lean := "WP.Analysis.formal_implicit_unique") (uses := "s2:ift:substitution")
For a nonsingular I-DvPhi, the zero-constant formal branch is unique. At each degree, the
substitution difference is exactly the linear Jacobian times the first differing coefficient.
:::

:::theorem "s2:ift:construct" (lean := "WP.Analysis.formal_implicit_exists_unique, WP.Analysis.normalizedImplicitInput_fixed_iff, WP.Analysis.normalizedImplicitInput_summable") (uses := "s2:ift:unique")
Preconditioning by the inverse Jacobian removes all unknown-variable linear terms, preserves
the exact fixed-point equations and input convergence radius, and yields a unique formal solution.
The proof works for arbitrary signed inputs and for dimension zero.
:::

:::theorem "s2:ift:analytic-input" (lean := "WP.Analysis.formalMultilinearOfMv_radius_ge, WP.Analysis.formalMultilinearOfMv_hasStrictFDerivAt") (uses := "s2:ift:substitution")
The original convergent multivariate coefficients construct an actual formal multilinear
series with at least the original radius. Its constant and linear terms agree exactly
with the original coefficients, so the implicit Jacobian is preserved.
:::

:::theorem "s2:ift:analytic-branch" (lean := "WP.Analysis.exists_analytic_implicit_branch") (uses := "s2:ift:analytic-input")
The analytic inverse theorem supplies a local analytic branch for the original input
and nonsingular Jacobian, retaining arbitrary signed coefficients and dimension zero.
:::

:::theorem "s2:ift:taylor" (lean := "WP.Analysis.scalarTaylor_summable, WP.Analysis.scalarTaylor_eval_mvPolynomial, WP.Analysis.finite_family_common_radius") (uses := "s2:ift:analytic-branch")
The branch Taylor series has a common positive absolute-convergence radius. Finite
total-degree truncation identifies analytic composition with the original finite substitution.
:::

:::theorem "s2:ift:analytic" (lean := "WP.External.convergent_formal_implicit_solution") (uses := "s2:ift:construct, s2:ift:taylor")
Formal uniqueness identifies every supplied zero-constant formal branch with the actual
analytic branch Taylor series. The exact original convergence theorem now has a complete proof.
:::

{blueprint_graph}
