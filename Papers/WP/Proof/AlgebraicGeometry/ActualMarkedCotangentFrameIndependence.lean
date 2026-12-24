import Papers.WP.Proof.AlgebraicGeometry.ActualCotangentFrameScalarPull

/-! Algebraic changes of chart frames induce smooth frame isomorphisms on
the underlying marked cotangent line, using the actual overlap points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem unitComparison_square {X : Scheme.{0}} {M N : X.Modules}
    (e : M ≅ N) (r r' : unit X ≅ M) (t t' : unit X ≅ N) :
    unitIsoCoefficient (r ≪≫ e ≪≫ t.symm) * unitIsoCoefficient (r' ≪≫ r.symm) =
      unitIsoCoefficient (r' ≪≫ e ≪≫ t'.symm) * unitIsoCoefficient (t' ≪≫ t.symm) := by
  rw [mul_comm, ← unitIsoCoefficient_comp, ← unitIsoCoefficient_comp]
  apply congrArg unitIsoCoefficient
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc (obj := X.Modules),
    Iso.inv_hom_id_assoc]

namespace MarkedComplexCharts

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E} {g n : ℕ}
    (X : MarkedComplexCharts C g n) (j : Fin n) (R T : X.Frames j)

def frameUnit (i : I) : Γ(X.B i, ⊤)ˣ := unitIsoCoefficient (T i ≪≫ (R i).symm)

theorem transition_scalar (a : A) :
    (X.transition j R a : Γ(X.W a, ⊤)) *
      (X.span a).left.appTop (X.frameUnit j R T (C.source a) : Γ(X.B (C.source a), ⊤)) =
    (X.transition j T a : Γ(X.W a, ⊤)) *
      (X.span a).right.appTop (X.frameUnit j R T (C.target a) : Γ(X.B (C.target a), ⊤)) := by
  unfold frameUnit
  rw [← framePullback_scalar, ← framePullback_scalar]
  exact congrArg Units.val (unitComparison_square
    (markedCotangentOnSpan (X.span a).onCartesianFamilies j)
    (framePullback _ (R _)) (framePullback _ (T _)) (framePullback _ (R _)) (framePullback _ (T _)))

def lineIso : OpenComplexLineFrameIso (X.line j R) (X.line j T) where
  scalar i := complexRegularValue (X.chart i).point (X.frameUnit j R T i)
  smooth i := (X.chart i).regular _
  nonzero i _ hx := (X.chart i).unit_ne_zero (X.frameUnit j R T i) hx
  compatible a x hx := by
    have h := congrArg (complexPointEval ((X.comparison a).point ⟨x, hx⟩))
      (X.transition_scalar j R T a)
    rw [map_mul, map_mul, complexPointEval_comap, complexPointEval_comap,
      X.source a x hx, X.target a x hx] at h
    rw [X.changeFrame_eq j R a hx, X.changeFrame_eq j T a hx,
      complexRegularValue_on _ _ (C.overlapSub a hx), complexRegularValue_on _ _ (C.mapsTo a hx)]
    exact h

end MarkedComplexCharts

end WP.AlgebraicGeometry.MarkedCurves
