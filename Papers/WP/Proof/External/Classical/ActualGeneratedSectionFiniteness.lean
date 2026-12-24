import Papers.WP.Proof.External.Classical.ActualPositiveFiniteCurvePowers

/-! Finite-dimensionality of all nonnegative twists of the second line
by successive integral hyperplane sections and the curve case. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {U V : W.Opens}

namespace Bivariate
local notation "R₂" => MvPolynomial Bool ℝ
local notation "X₁" => MvPolynomial.X (R := ℝ) false
local notation "X₂" => MvPolynomial.X (R := ℝ) true

open Filter
variable {P F G H : W.Modules} {d : ℕ}

variable {t : T ⟶ W} {R : Scheme.{0}} {n : ℕ}


variable [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q]

theorem finite_twist_integral (hm : HasGeneratedCharts q M)
    [IsClosedImmersion t] [IsIntegral T] (hd : topologicalKrullDim T ≤ ↑d) (n : ℕ) :
    FiniteTwist q M t n := by
  induction d generalizing T n with
  | zero => exact finite_twist_dim_zero hm.cover.frames (by simpa using hd) n
  | succ d ih =>
    by_cases h : 1 < topologicalKrullDim T
    · obtain ⟨R, i, hr, hi, _, ⟨e⟩, hr'⟩ :=
        IntegralSectionsAboveCurve.cut hm.integral_sections (q := q) (t := t) h hd
      exact finite_on_cut hm.cover.frames e (fun n => ih (t := i ≫ t) hr' n) n
    · exact finite_twist_curve hm.cover (le_of_not_gt h) n

theorem finite_twist_ambient [IsIntegral W] (hm : HasGeneratedCharts q M)
    (hd : topologicalKrullDim W ≤ ↑d) (n : ℕ) :
    Module.Finite K (globalSpace q ((powerStep (lineDual M) n).obj (unit W))) :=
  finite_isomorphic ((powerStep (lineDual M) n).mapIso
    ((Scheme.Modules.pushforwardId W).app (unit W)))
    (finite_twist_integral hm (t := 𝟙 W) hd n)

end Bivariate
end WP.NefFoundations
