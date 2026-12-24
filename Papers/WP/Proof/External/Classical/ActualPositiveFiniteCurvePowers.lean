import Papers.WP.Proof.External.Classical.ActualPositiveCutSections

/-! The initial exponent is controlled by properness. In relative dimension
at most one, a single effective divisor has finite support with all multiplicities. -/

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


variable [IsProper q] [IsClosedImmersion t]

theorem finite_twist_zero [IsIntegral T] (M : W.Modules) :
    FiniteTwist q M t 0 := by
  let _ := unitSections_finite (t ≫ q)
  let e := (nativeSections q (directUnit t)).trans (actualClosedDivisorGroundSectionsEquiv q t)
  exact Module.Finite.equiv e.symm

theorem finite_twist_dim_zero (hm : HasUnitFrames M) (hd : topologicalKrullDim T ≤ 0) (n : ℕ) :
    FiniteTwist q M t n := by
  let C : SurfacePointCut q := ⟨T, t, inferInstance, actualProperZeroDimensional_isFinite _ hd⟩
  obtain ⟨O, ho, _, ⟨u⟩⟩ := hm.dual.affine_cover
  let _ := C.functions_finite_rank.1
  let e := (globalIso q (powerStep_point (lineDual M) O ho u C n).some).trans
    (nativePointFunctions C)
  exact Module.Finite.equiv e.symm

theorem finite_on_cut [IsIntegral T] (hm : HasUnitFrames M)
    {i : R ⟶ T} [IsClosedImmersion i] (e : (Scheme.Modules.pullback t).obj M ≅ ideal i)
    (h : ∀ n : ℕ, FiniteTwist q M (i ≫ t) n) (n : ℕ) : FiniteTwist q M t n := by
  induction n with
  | zero => exact finite_twist_zero M
  | succ n ih => exact finite_cut_step hm e ih (h _)

theorem finite_twist_curve [IsIntegral T] (hm : HasSectionCover M)
    (hd : topologicalKrullDim T ≤ 1) (n : ℕ) : FiniteTwist q M t n := by
  have hg := hm.pullback t
  obtain ⟨R, i, hi, ⟨e⟩, _⟩ :=
    exists_divisor_off_point (q := t ≫ q) hg.frames hg.generated (genericPoint ↥T)
  have hc := hg.frames.ideal_equations e
  have hr : topologicalKrullDim R ≤ 0 := by
    simpa using cartier_dimension_drop i hc (n := 0) (by simpa using hd)
  exact finite_on_cut hm.frames e (finite_twist_dim_zero hm.frames hr) n

end Bivariate
end WP.NefFoundations
