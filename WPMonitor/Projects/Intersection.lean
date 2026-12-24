import VersoBlueprint
import WPFormalization.Intersection.KdV.GenusKdV.OriginalKdV
import WPFormalization.Intersection.FullString
import WPFormalization.Volumes.BoundaryVolumeStableUpper
import WPFormalization.External.BoundaryVolumeComparison
import WPFormalization.Intersection.TwoPointEstimate
import WPFormalization.Intersection.FormalEvolutionUnique
import WPFormalization.Intersection.NormalizedSolution
import WPFormalization.Intersection.DVVPivotTwo
import WPFormalization.Intersection.KdVGenusTwo
import WPFormalization.Intersection.Uniqueness
import WPFormalization.Intersection.GenusZero
import WPFormalization.Intersection.OnePoint
import WPFormalization.Intersection.KdVGenusOne
import WPFormalization.External.IntersectionEstimates

open Verso.Genre Verso.Genre.Manual Informal

#doc (Manual) "S2-DVV-UNIQUE · Numerical uniqueness" =>

Global scope: INT-PSI, INT-ONE, INT-TWO, INT-KDV and PI-IZ.
The first delivery proves uniqueness and the stable genus-zero dimension-matching formulas;
existence of geometric intersection numbers remains separate.

:::definition "s2:dvv:spec" (lean := "WP.PsiTheory")
The existing numerical theory includes vanishing, base values, symmetry, string, dilaton and DVV.
A declaration of this type does not construct its actual geometric realization.
:::

:::lemma_ "s2:dvv:induction" (lean := "WP.weighted_nonneg_aux, WP.doubleWeight_pos, WP.selected_partition_length") (uses := "s2:dvv:spec")
Existing strong induction on stable complexity supplies a proof organization for DVV.
The positivity theorem has an explicit PsiTheory parameter. Its verified proof does not discharge
that parameter or construct geometric objects.
:::

:::theorem "s2:dvv:uniqueness" (lean := "WP.weighted_unique, WP.psi_unique, WP.PsiTheory.eq_of_unique") (uses := "s2:dvv:spec, s2:dvv:induction")
For every two PsiTheory values P and Q, every genus g and every integer degree list d,
P.psi g d equals Q.psi g d. Strong induction handles unstable split factors by vanishing
before applying a strict complexity decrease. The numerical records are equal as well.
This proves uniqueness, without asserting existence of a geometric theory.
:::

:::theorem "s2:dvv:transfer" (lean := "WP.PsiTheory.transfer, WP.pure_unique, WP.pureC_unique, WP.shifted_unique, WP.normalized_unique, WP.mixedBracket_unique") (uses := "s2:dvv:uniqueness")
Every property transfers between numerical theories. Pure, weighted-normalized, shifted,
endpoint-normalized and mixed quantities agree with their original scaling intact.
Applying this bridge to actual geometry still requires a constructed geometric theory.
:::

:::theorem "s2:dvv:genus-zero" (lean := "WP.pure_genus_zero, WP.pureC_genus_zero") (uses := "s2:dvv:spec")
For every nonnegative genus-zero degree list of length n at least 3 and sum n-3,
the unnormalized intersection number is
(n-3)! divided by the product of the degree factorials. The normalized formula retains
the precise odd-factorial and power-of-three factors. This follows from string, symmetry,
vanishing and the fixed three-point value, without assuming a separate classical formula.
:::

:::theorem "s2:dvv:kdv" (lean := "WP.External.integrated_first_kdv") (uses := "s2:dvv:spec")
The exact original integrated first KdV identity and descendant version are proved for every original numerical PsiTheory. The actual tau coefficients supply a complete numerical instance; uniqueness transfers the proved identity with all original constants and labelled multiplicities. Geometric realization is not assumed or constructed here.
:::

:::theorem "s2:dvv:one-point" (lean := "WP.one_point") (uses := "s2:dvv:spec, s2:dvv:kdv")
The original one-point formula retains its exact numerical PsiTheory parameter and normalization. Its formerly deferred KdV dependency is now proved; fresh review of the entire original proof closure is required before upgrading INT-ONE from its historical reduction to direct completion.
:::

:::theorem "s2:dvv:kdv-core" (lean := "WP.firstKdVIdentity_of_core") (uses := "s2:dvv:spec")
This reusable fixed-genus reduction compares arbitrary lists with the finite-dimensional core and retains an explicit core premise. The complete all-genus proof is now supplied by the actual numerical theory below; this earlier reduction is not itself an additional unresolved root.
:::

:::theorem "s2:dvv:kdv-genus-one" (lean := "WP.integrated_first_kdv_genus_one") (uses := "s2:dvv:kdv-core, s2:dvv:genus-zero")
At genus one the only core is the singleton degree two. The existing genus-one initial
value and the fully proved genus-zero formula close this case, giving the integrated
first KdV identity for every signed descendant list without using the external KdV root.
:::

:::theorem "s2:dvv:kdv-genus-two" (lean := "WP.integrated_first_kdv_genus_two") (uses := "s2:dvv:kdv-core")
An exact rational DVV evaluator, correct at sufficient fuel, proves the five genus-two
core tails. The original string/dilaton reduction then proves the original integrated first
KdV identity for every signed list at genus two, including arbitrarily long tails. The proof
does not invoke the external KdV or one-point root.
:::

:::theorem "s2:dvv:pivot-two" (lean := "WP.psi_dvv_pivot_two") (uses := "s2:dvv:spec")
The original numerical PsiTheory gives the exact pivot-two DVV equation for every genus
at least one and every nonnegative tail, with its exact labelled multiplicities and splitting
constants. This useful bridge
retains the PsiTheory parameter and does not identify it with the formal hierarchy.
:::

:::theorem "s2:dvv:lenard" (lean := "WP.Analysis.DifferentialPolynomials.lenardDensity, WP.Analysis.DifferentialPolynomials.lenardDensity_recursion")
A terminating triangular resolvent recursion constructs actual differential polynomials
in the rational ring with unbounded jet variables. The quadratic formal-series identity
proves every normalized Lenard recurrence, with the exact initial densities and constants.
:::

:::theorem "s2:dvv:all-flows" (lean := "WP.Analysis.DifferentialPolynomials.lenardDensity_tau_symmetry, WP.Analysis.DifferentialPolynomials.kdvEvolution_commute, WP.Analysis.DifferentialPolynomials.kdvEvolution_commutator") (uses := "s2:dvv:lenard")
The actual coefficientwise evolutionary derivations satisfy the linearized resolvent
identity. Tail comparison proves tau symmetry and vanishing commutator for every pair
of normalized KdV flow indices. Tau symmetry here does not construct a tau potential.
:::

:::theorem "s2:dvv:formal-solution" (lean := "WP.Analysis.DifferentialPolynomials.formalEvolutionHom, WP.Analysis.DifferentialPolynomials.formalEvolutionHom_unique, WP.Analysis.DifferentialPolynomials.formalKdVSolution_equation, WP.Analysis.DifferentialPolynomials.formalKdVSolution_first_kdv, WP.Analysis.DifferentialPolynomials.topologicalKdVSolution, WP.Analysis.DifferentialPolynomials.topologicalKdVSolution_initial_axis") (uses := "s2:dvv:all-flows")
Commuting flows and exact multi-factorials construct the actual rational formal solution in all time variables, with first dispersion coefficient 1/12 and initial axis x. The same solution now has the normalized tau potential, full string/Virasoro equations and original numerical PsiTheory coefficient identification described below.
:::

:::theorem "s2:dvv:two-point" (lean := "WP.two_point_from_kdv, WP.two_point") (uses := "s2:dvv:kdv, s2:dvv:one-point")
The exact original two-point bound preserves every genus, degree, constant and numerical PsiTheory parameter. Its original coefficient-recurrence proof now has a proved KdV dependency. Full current closure auditing, rather than this dependency change alone, supports direct INT-TWO registration.
:::

:::theorem "s2:dvv:genus-zero-boundary" (lean := "WP.boundaryVolumeModel_stable_upper, WP.External.wpVolume_genus_zero_boundary_upper") (uses := "s2:complex:hadamard, s2:complex:rouche")
Actual mixed-bracket monotonicity bounds stable boundary coefficients by the cusp model.
The positive boundary-weight sum gives exactly exp(sum of lengths divided by two).
The original genus-zero target keeps n at least three, nonnegative physical lengths and
the original PsiTheory and WeilPeterssonGeometry parameters. Its earlier Hadamard/Rouche
dependencies are checked jointly with those Round 4 proofs; no geometric instance is created.
:::



:::theorem "s2:dvv:actual-tau" (lean := "WP.Analysis.DifferentialPolynomials.topologicalTauPotential, WP.Analysis.DifferentialPolynomials.topologicalTauPotential_hessian, WP.Analysis.DifferentialPolynomials.pderiv_zero_twice_topologicalTauPotential, WP.Analysis.DifferentialPolynomials.coeff_zero_topologicalTauPotential, WP.Analysis.DifferentialPolynomials.topologicalTauPotential_one_point, WP.Analysis.DifferentialPolynomials.topologicalTauPotential_genus_one_base") (uses := "s2:dvv:formal-solution")
The actual rational infinite-variable potential is constructed from a closed symmetric Hessian. Its second spatial derivative is the original topological KdV solution; the constant and every linear coefficient are fixed, including 1/24 at t1. No PsiTheory or unproved hierarchy/interface premise is supplied.
:::

:::theorem "s2:dvv:full-string" (lean := "WP.Analysis.DifferentialPolynomials.topologicalTauPotential_string") (uses := "s2:dvv:actual-tau")
The same constructed potential satisfies the full string equation with the exact t0 squared over two term and coefficientwise finite infinite-time sum. Full Virasoro and numerical coefficient identification are supplied below; geometric psi realization remains open.
:::



:::theorem "s2:dvv:full-virasoro" (lean := "WP.Analysis.DifferentialPolynomials.topologicalTauPotential_virasoro") (uses := "s2:dvv:full-string")
Every Virasoro residual of the same actual rational infinite-time tau potential vanishes. Infinite sums remain coefficientwise finite; all constants and the central term use the original normalization.
:::

:::theorem "s2:dvv:numerical-theory" (lean := "WP.Analysis.DifferentialPolynomials.tauCorrelator_support, WP.Analysis.DifferentialPolynomials.tauPsi, WP.Analysis.DifferentialPolynomials.tauPsi_vanish, WP.Analysis.DifferentialPolynomials.tauPsi_symmetry, WP.Analysis.DifferentialPolynomials.tauPsi_string, WP.Analysis.DifferentialPolynomials.tauPsi_dilaton, WP.Analysis.DifferentialPolynomials.tauPsi_dvv, WP.Analysis.DifferentialPolynomials.topologicalPsiTheory, WP.Analysis.DifferentialPolynomials.psi_eq_tauPsi, WP.Analysis.DifferentialPolynomials.numericalPsiTheory_nonempty") (uses := "s2:dvv:full-virasoro, s2:dvv:uniqueness")
Actual signed labelled derivatives have proved stable-genus support. Their genus-selected coefficients satisfy every original numerical field, giving a parameter-free WP.PsiTheory value, and original uniqueness identifies its coefficients with every P. This constructs a numerical theory; geometric psi intersections on DM remain an independent open obligation.
:::

{blueprint_graph}
