import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootIdealCornerBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedFoldedVisits

/-! The folded endpoint comes from the same measurable original marked
frame that contains the outgoing cubic corner. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

/-- The true finite ideal point dividing the two visits to a folded
leaf varies measurably with the original finite code and the chosen
actual marked incidences. The two red visits on its sides occur in
the very same root period lift as the marked finite start. -/
theorem exists_measurable_finiteOrigin_folded_visit_endpoint {X : Type*}
    [MeasurableSpace X] (F : ClassicalFiniteGeometrySource)
    (t : X → StrictFiniteTree 0) (ht : Measurable t)
    (hN : ∀ x, 2 ≤ (t x).val.1.numLeaves)
    (w : ∀ x, Vertex (.inl (t x).val)) (hw : Measurable (fun x => (w x).val))
    (hCubic : ∀ x, (vertexAngles (.inl (t x).val) (w x)).isSome) (k : Fin 3)
    (i : ∀ x, Fin ((t x).val.1.numLeaves+1))
    (hv : Measurable (fun x => ((F.realize (t x)).leafLabels (i x)).val.val))
    (hAdj : ∀ x, let v := ((F.realize (t x)).leafLabels (i x)).val
      AdjacentSides (.inl (t x).val) v 0 (w x) k ∨ AdjacentSides (.inl (t x).val) (w x) k v 0) :
    ∃ (f : X → ℍ) (r : X → ℝ), Measurable f ∧ Measurable r ∧ ∀ x,
      let R := F.realize (t x)
      let P := finiteOriginUnitFrame (t x) R
      let v := (R.leafLabels (i x)).val
      let G := finiteOriginKleinTileCorner (t x) R (v,1)
      let H := finiteOriginKleinTileCorner (t x) R (w x,1)
      ∃ (δ ε : R.cusps.lift.group) (y : ℍ),
        let S := P⁻¹*(δ:SL(2,ℝ))
        let T := P⁻¹*(ε:SL(2,ℝ))
        let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 2)
        let E := klein ⁻¹' segment ℝ (klein y) (G 2)
        f x = S • y ∧ (f x).re ∈ Ico (0:ℝ) 1 ∧
        finiteOriginKleinDualCenter (t x) R (w x,1) = klein y ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (H (k+1)) = Complex.I ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (H k) = Complex.I ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 2) = q ∧
        q ≠ Complex.I ∧ r x = q.re/(1-q.im) ∧ (f x).re < r x ∧ r x < (T • y).re ∧
        (∀ z ∈ E, S • z ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
          T • z ∈ frontier (originHeightCell R.cusps.lift.group P)) ∧
        (fun z : ℍ => (S • z).re) '' E = Ico (f x).re (r x) ∧
        (fun z : ℍ => (T • z).re) '' E = Ioc (r x) (T • y).re := by
  obtain ⟨f,δ,hf,hFrame,hF⟩ :=
    exists_measurable_finiteOrigin_cubic_corner_red_frame F t ht hN w hw hCubic (k+1)
  let R (x : X) := F.realize (t x)
  let P (x : X) := finiteOriginUnitFrame (t x) (R x)
  let v (x : X) := ((R x).leafLabels (i x)).val
  let S (x : X) := (P x)⁻¹*(δ x:SL(2,ℝ))
  let q (x : X) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S x))
    (finiteOriginKleinTileCorner (t x) (R x) (v x,1) 2)
  let r (x : X) := (q x).re/(1-(q x).im)
  have hq : Measurable q :=
    measurable_finiteOrigin_ideal_corner_in_marked_root_frame F t ht v hv δ hFrame 2
  have hr : Measurable r := (Complex.continuous_re.measurable.comp hq).div
    (measurable_const.sub (Complex.continuous_im.measurable.comp hq))
  refine ⟨f,r,hf,hr,fun x => ?_⟩
  let y := (S x)⁻¹ • f x
  obtain ⟨hPhase,_,hInf,hy⟩ := hF x
  obtain ⟨ab,hAngles⟩ := Option.isSome_iff_exists.mp (hCubic x)
  obtain ⟨ε,hε,hShare,hFinite,hStart,hEnd,hRed,hImage₀,hImage₁⟩ :=
    actual_finite_folded_marked_root_visit_intervals (t x) (R x) (hN x)
      (i x) (w x) k (hAdj x) ab hAngles 1 (δ x) y hy.symm hInf
  have hFy : f x = S x • y := (smul_inv_smul (S x) (f x)).symm
  refine ⟨δ x,ε,y,hFy,hPhase,hy.symm,hInf,hε,hShare,hFinite,rfl,?_,hEnd,hRed,?_,hImage₁⟩
  · rwa [hFy]
  · rw [hFy]
    exact hImage₀

end WP.V5.Brownian.BC
