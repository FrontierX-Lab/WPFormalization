import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPAllCuffsSeparating
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCenteredChart

/-! The strict original centered Fenchel–Nielsen readout sends the actual
physical shape twist tangent to its literal unit coordinate vector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

private theorem actual_finite_wp_fn_affine_twist_deriv {ι : Type*} [Finite ι] [DecidableEq ι]
    (a : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    HasDerivAt (fun t : ℝ => (a.1, fun j => a.2 j + if j = i then t else 0))
      (0,Pi.single i 1) 0 := by
  let _ : Fintype ι := Fintype.ofFinite _
  apply (hasDerivAt_const (0 : ℝ) a.1).prodMk
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [ite_true,Pi.single_eq_same,id_eq] using
      (hasDerivAt_id (0 : ℝ)).const_add (a.2 i)
  · simp only [ite_eq_right hj,Pi.single_eq_of_ne hj]
    exact
      (hasDerivAt_const (0 : ℝ) (a.2 j + 0))

/-- A genuine separating marked twist through the original strict shape has
zero marked length derivative and unit speed in its own marked FN coordinate. -/
theorem actual_finite_wp_shape_fn_twist_differential {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    {D : ReferencePants (openingOldReference R.val) R.val.cusps.peripheral 0}
    (F : ClassicalFNCoordinates D) (f : Coordinates s → FNCoordinateSpace 0 (s.numLeaves + 2))
    (hRead : ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      (F.chart (toMarkedClass (actualFiniteCommonShapeNativeMarkedRepresentation hx hy R T))).val =
        f (bcFiniteForestLogLambdaRatios s y))
    (hF : HasStrictFDerivAt f (fderiv ℝ f (bcFiniteForestLogLambdaRatios s x))
      (bcFiniteForestLogLambdaRatios s x))
    (i : Fin (pantsDimension 0 (s.numLeaves + 2))) :
    ∃ z : ℝ → Coordinates s, z 0 = bcFiniteForestLogLambdaRatios s x ∧ ContDiffAt ℝ 1 z 0 ∧
      (∀ᶠ t in 𝓝 0, ∃ y, StrictAdmissible 0 s y ∧ z t = bcFiniteForestLogLambdaRatios s y) ∧
      fderiv ℝ f (bcFiniteForestLogLambdaRatios s x) (deriv z 0) = (0,Pi.single i 1) := by
  classical
  obtain ⟨σ,A,Q,z,Y,T,hTw,hChart,hBase,hz,hQ,hQC,hPath⟩ :=
    exists_actual_finite_wp_separating_twist_path x hx R F i
      (actual_finite_wp_reference_cuff_separating x hx R D i)
  let base := actualFiniteCommonShapeNativeMarkedRepresentation hx hx R R
  let a := (F.chart (toMarkedClass base)).val
  have hAff : (fun t => f (z t)) =ᶠ[𝓝 0]
      (fun t : ℝ => (a.1,fun j => a.2 j + if j = i then t else 0)) := by
    filter_upwards [hPath] with t ht
    rw [ht.1,←hRead (Y t).val (Y t).property (T t),←ht.2.1,hChart]
  have hDerivz : HasDerivAt z (deriv z 0) 0 := (hz.differentiableAt (by norm_num)).hasDerivAt
  have hDf : HasFDerivAt f (fderiv ℝ f (bcFiniteForestLogLambdaRatios s x)) (z 0) := by
    rw [hBase]
    exact hF.hasFDerivAt
  have hComp : HasDerivAt (fun t => f (z t))
      (fderiv ℝ f (bcFiniteForestLogLambdaRatios s x) (deriv z 0)) 0 :=
    hDf.comp_hasDerivAt 0 hDerivz
  refine ⟨z,hBase,hz,hPath.mono (fun t ht => ⟨(Y t).val,(Y t).property,ht.1⟩),?_⟩
  exact hComp.unique ((actual_finite_wp_fn_affine_twist_deriv a i).congr_of_eventuallyEq hAff)

end WP.V5.Brownian.BC.FiniteForestGeometry
