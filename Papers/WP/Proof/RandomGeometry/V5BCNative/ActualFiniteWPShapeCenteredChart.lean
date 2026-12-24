import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeAxialLength
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSampledCuspedFN
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The original centered marked FN chart reads the smooth finite
holonomy words of each original strict shape in its log-lambda coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.Statements WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead

private theorem actual_finite_origin_sample_ratios_contDiffAt {s : Shape} {z : Coordinates s}
    (L : Coordinates s → ℝ) (T : Fin 4 → Coordinates s → ℝ) (r : ℝ)
    (hr : 0 < r) (hL : ContDiffAt ℝ 1 L z) (hT : ∀ i, ContDiffAt ℝ 1 (T i) z)
    (hL₀ : 0 < L z)
    (hA₀ : 0 < (actualOriginTraceCoefficientSamples (L z) r (T 1 z) (T 2 z) (T 3 z)).1)
    (hB₀ : 0 < (actualOriginTraceCoefficientSamples (L z) r (T 1 z) (T 2 z) (T 3 z)).2) :
    ContDiffAt ℝ 1 (fun x =>
      let A := actualOriginTraceCoefficientSamples (L x) r (T 1 x) (T 2 x) (T 3 x)
      Neg.neg (Real.log (A.2 / A.1) / (2 * r))) z := by
  let E (x : Coordinates s) := Real.exp (r * L x)
  let F (x : Coordinates s) := Real.exp (-(r * L x))
  let U (x : Coordinates s) := (T 3 x + T 1 x - 2 * T 2 x) / (E x + F x - 2)
  let V (x : Coordinates s) := (T 3 x - T 1 x) / (E x - F x)
  have hE : ContDiffAt ℝ 1 E z := Real.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul hL)
  have hF : ContDiffAt ℝ 1 F z :=
    Real.contDiff_exp.contDiffAt.comp z ((contDiffAt_const.mul hL).neg)
  obtain ⟨h1,h2⟩ := actual_origin_exp_separated_samples (r * L z) (mul_pos hr hL₀)
  have hU : ContDiffAt ℝ 1 U z :=
    (((hT 3).add (hT 1)).sub (contDiffAt_const.mul (hT 2))).div
      ((hE.add hF).sub contDiffAt_const) h1
  have hV : ContDiffAt ℝ 1 V z := ((hT 3).sub (hT 1)).div (hE.sub hF) h2
  have hp : 0 < (U z + V z) / 2 := hA₀
  have hn : 0 < (U z - V z) / 2 := hB₀
  have hRatio := ((hU.sub hV).div_const 2).div ((hU.add hV).div_const 2) hp.ne'
  have hLog := (Real.contDiffAt_log.mpr (div_pos hn hp).ne').comp z hRatio
  exact (hLog.div_const (2 * r)).neg

/-- The centered FN readout in the literal finite physical ratios. -/
def actualFiniteShapeCenteredFN {s : Shape}
    (w : Fin (pantsDimension 0 (s.numLeaves + 2)) → Fin 4 → FreeGroup (LeafIndex s))
    (r : Fin (pantsDimension 0 (s.numLeaves + 2)) → ℝ)
    (z : Coordinates s) : FNCoordinateSpace 0 (s.numLeaves + 2) :=
  (fun j => actualFiniteShapeRelativeLength s z (w j 0), fun j =>
    let L := actualFiniteShapeRelativeLength s z (w j 0)
    let T (i : Fin 4) := actualFiniteShapeRelativeAbsTrace s z (w j i)
    let A := actualOriginTraceCoefficientSamples L (r j) (T 1) (T 2) (T 3)
    Neg.neg (Real.log (A.2 / A.1) / (2 * r j)))

/-- Fixed original source words give the exact marked FN chart and strict
differential in the original finite intrinsic log ratios. -/
theorem actual_finite_common_shape_centered_fn_readout_of_fixed_marking {s : Shape}
    {x : Coordinates s} (hx : StrictAdmissible 0 s x)
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    {A : CofiniteSurfaceGroup} {P : PeripheralSystem A.val (s.numLeaves + 2)}
    {D : ReferencePants A P 0} (E : Deck A.val ≃* Deck (openingOldReference R.val).val)
    (M : ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y),
      ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩ → MarkedRepresentation P)
    (hM : ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩) (d : Deck A.val),
      (M y hy S).val.hom d = (actualFiniteCommonShapeRepresentation x y R.val S.val).hom (E d))
    (C : ClassicalFNCoordinates D) :
    let I := Fin (pantsDimension 0 (s.numLeaves + 2))
    ∃ (F : ClassicalFNCoordinates D) (w : I → Fin 4 → FreeGroup (LeafIndex s)) (r : I → ℝ),
      markedFNMeasure F = markedFNMeasure C ∧
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let z := bcFiniteForestLogLambdaRatios s y
        let f := actualFiniteShapeCenteredFN w r
        (F.chart (toMarkedClass (M y hy S))).val = f z ∧ HasStrictFDerivAt f (fderiv ℝ f z) z := by
  intro I
  obtain ⟨F,r,W,hMeasure,hr,hAx,hChart⟩ := actual_marked_cusp_fn_chart_from_axial_word_samples C
  let G := actualFiniteShapeWordEquiv x R.val
  let w (j : I) (i : Fin 4) := G.symm (E (W j i))
  refine ⟨F,w,r,hMeasure,?_⟩
  intro y hy S z f
  let ρ := M y hy S
  let l (j : I) := physicalLength (ρ.val.hom (W j 0))
  let T (j : I) (i : Fin 4) := 2 * Real.cosh (physicalLength (ρ.val.hom (W j i)) / 2)
  let A (j : I) := actualOriginTraceCoefficientSamples (l j) (r j) (T j 1) (T j 2) (T j 3)
  have hWord (j : I) (i : Fin 4) : actualFiniteShapeWordEquiv x R.val (w j i) = E (W j i) :=
    G.apply_symm_apply _
  have hData (j : I) (i : Fin 4) :
      2 < actualFiniteShapeRelativeAbsTrace s z (w j i) ∧
      actualFiniteShapeRelativeLength s z (w j i) = physicalLength (ρ.val.hom (W j i)) ∧
      actualFiniteShapeRelativeAbsTrace s z (w j i) = T j i := by
    have h := actual_finite_common_shape_relative_length_readout x y hy R.val S.val (w j i)
    rw [hWord j i,←hM y hy S (W j i)] at h
    exact h (hAx ρ j i)
  have hLength (j) : actualFiniteShapeRelativeLength s z (w j 0) = l j := (hData j 0).2.1
  have hTrace (j) (i) : actualFiniteShapeRelativeAbsTrace s z (w j i) = T j i := (hData j i).2.2
  have hA (j) : actualOriginTraceCoefficientSamples
      (actualFiniteShapeRelativeLength s z (w j 0)) (r j)
      (actualFiniteShapeRelativeAbsTrace s z (w j 1))
      (actualFiniteShapeRelativeAbsTrace s z (w j 2))
      (actualFiniteShapeRelativeAbsTrace s z (w j 3)) = A j := by
    rw [hLength,hTrace,hTrace,hTrace]
  have hChart' := hChart ρ
  have hPos : ∀ j, 0 < l j ∧ 0 < (A j).1 ∧ 0 < (A j).2 := hChart'.1
  constructor
  · change (F.chart (toMarkedClass ρ)).val = f z
    rw [hChart'.2]
    apply Prod.ext
    · funext j
      change l j = actualFiniteShapeRelativeLength s z (w j 0)
      exact (hLength j).symm
    · funext j
      change -(Real.log ((A j).2 / (A j).1) / (2 * r j)) = _
      dsimp only [f,actualFiniteShapeCenteredFN]
      rw [hA j]
  · have hDiff : ContDiffAt ℝ 1 f z := by
      dsimp only [f,actualFiniteShapeCenteredFN]
      have hL (j) := actual_finite_shape_relative_length_contDiffAt s z (w j 0) (hData j 0).1
      apply ContDiffAt.prodMk (contDiffAt_pi.mpr hL)
      apply contDiffAt_pi.mpr
      intro j
      exact actual_finite_origin_sample_ratios_contDiffAt
        (fun p => actualFiniteShapeRelativeLength s p (w j 0))
        (fun i p => actualFiniteShapeRelativeAbsTrace s p (w j i)) (r j) (hr j) (hL j)
        (fun i => actual_finite_shape_relative_absTrace_contDiffAt s z (w j i) (hData j i).1)
        ((hLength j).symm ▸ (hPos j).1)
        ((hA j).symm ▸ (hPos j).2.1)
        ((hA j).symm ▸ (hPos j).2.2)
    exact hDiff.hasStrictFDerivAt (by norm_num)

/-- A centered FN chart for the original shape reads its physical holonomy words smoothly. -/
theorem actual_finite_common_shape_centered_fn_readout_of_geometric_marking {s : Shape}
    {x : Coordinates s} (hx : StrictAdmissible 0 s x)
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    {D : ReferencePants (openingOldReference R.val) R.val.cusps.peripheral 0}
    (hMark : ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
      (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
      HasGeometricMarking (openingOldReference R.val)
        (actualFiniteCommonShapeRepresentation x y R.val S.val))
    (C : ClassicalFNCoordinates D) :
    let I := Fin (pantsDimension 0 (s.numLeaves + 2))
    ∃ (F : ClassicalFNCoordinates D) (w : I → Fin 4 → FreeGroup (LeafIndex s)) (r : I → ℝ),
      markedFNMeasure F = markedFNMeasure C ∧
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let z := bcFiniteForestLogLambdaRatios s y
        let f := actualFiniteShapeCenteredFN w r
        (F.chart (toMarkedClass
          (actualFiniteCommonShapeMarkedRepresentationOfGeometricMarking hx hy R S
            (hMark y hy S)))).val =
          f z ∧ HasStrictFDerivAt f (fderiv ℝ f z) z :=
  actual_finite_common_shape_centered_fn_readout_of_fixed_marking hx R (MulEquiv.refl _)
    (fun y hy S => actualFiniteCommonShapeMarkedRepresentationOfGeometricMarking hx hy R S
      (hMark y hy S)) (fun _ _ _ _ => rfl) C

/-- One common marked FN chart for the fixed original shape has the same
marked volume and a strict derivative in its physical log-lambda ratios. -/
theorem actual_finite_common_shape_centered_fn_readout {s : Shape}
    (hc : ClassicalOrientedFiniteEndsMarking) {x : Coordinates s} (hx : StrictAdmissible 0 s x)
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    {D : ReferencePants (openingOldReference R.val) R.val.cusps.peripheral 0}
    (C : ClassicalFNCoordinates D) :
    let I := Fin (pantsDimension 0 (s.numLeaves + 2))
    ∃ (F : ClassicalFNCoordinates D) (w : I → Fin 4 → FreeGroup (LeafIndex s)) (r : I → ℝ),
      markedFNMeasure F = markedFNMeasure C ∧
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let z := bcFiniteForestLogLambdaRatios s y
        let f := actualFiniteShapeCenteredFN w r
        (F.chart (toMarkedClass (actualFiniteCommonShapeMarkedRepresentation hc hx hy R S))).val =
          f z ∧ HasStrictFDerivAt f (fderiv ℝ f z) z := by
  exact actual_finite_common_shape_centered_fn_readout_of_geometric_marking hx R
    (fun y hy S => (actualFiniteCommonShapeMarkedRepresentation hc hx hy R S).property.marking) C

/-- The actual finite tile family has its centered marked FN readout and strict derivative. -/
theorem actual_finite_common_shape_native_centered_fn_readout {s : Shape}
    {x : Coordinates s} (hx : StrictAdmissible 0 s x)
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    {D : ReferencePants (openingOldReference R.val) R.val.cusps.peripheral 0}
    (C : ClassicalFNCoordinates D) :
    let I := Fin (pantsDimension 0 (s.numLeaves + 2))
    ∃ (F : ClassicalFNCoordinates D) (w : I → Fin 4 → FreeGroup (LeafIndex s)) (r : I → ℝ),
      markedFNMeasure F = markedFNMeasure C ∧
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        (S : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let z := bcFiniteForestLogLambdaRatios s y
        let f := actualFiniteShapeCenteredFN w r
        (F.chart (toMarkedClass
          (actualFiniteCommonShapeNativeMarkedRepresentation hx hy R S))).val =
          f z ∧ HasStrictFDerivAt f (fderiv ℝ f z) z := by
  exact actual_finite_common_shape_centered_fn_readout_of_geometric_marking hx R
    (fun y hy S => actual_finite_common_shape_has_geometric_marking x y hx hy R.val S.val) C

end WP.V5.Brownian.BC.FiniteForestGeometry
