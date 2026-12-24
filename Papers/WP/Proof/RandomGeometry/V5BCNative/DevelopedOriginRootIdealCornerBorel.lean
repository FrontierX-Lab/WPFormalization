import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIdealCornerReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootCornerBorel

/-! Ideal images in the same actual measurable original root frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

/-- The original ideal chart corner shares the same measurable development
as the two finite images in the given marked root frame. -/
theorem measurable_finiteOrigin_ideal_corner_in_marked_root_frame {X : Type*}
    [MeasurableSpace X] (F : ClassicalFiniteGeometrySource)
    (t : X → StrictFiniteTree 0) (ht : Measurable t)
    (v : ∀ x, Vertex (.inl (t x).val)) (hv : Measurable (fun x => (v x).val))
    (δ : ∀ x, (F.realize (t x)).cusps.lift.group)
    (hFrame : ∀ u : X → ℍ, Measurable u → Measurable (fun x =>
      ((finiteOriginUnitFrame (t x) (F.realize (t x)))⁻¹*(δ x:SL(2,ℝ))) • u x))
    (j : Fin 3) :
    Measurable (fun x =>
      let R := F.realize (t x)
      let P := finiteOriginUnitFrame (t x) R
      let S := P⁻¹*(δ x:SL(2,ℝ))
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S)
        (finiteOriginKleinTileCorner (t x) R (v x,1) j)) := by
  let R (x : X) := F.realize (t x)
  let S (x : X) := (finiteOriginUnitFrame (t x) (R x))⁻¹*(δ x:SL(2,ℝ))
  let A (x : X) := finiteOriginKleinChart (t x) (R x) (v x)
  let B (x : X) := S x*A x*triangleCornerSL j
  let p (z : ℍ) (x : X) := S x • ((R x).geometry.atlas.chart (v x) • (triangleCornerSL j • z))
  let z₂ : ℍ := ⟨⟨0,2⟩,by norm_num⟩
  have hp (z : ℍ) : Measurable (p z) := hFrame _ (measurable_actual_developed_point_family
    (fun x => .inl (t x).val) ((measurable_inl.comp measurable_subtype_coe).comp ht)
    (fun x => (R x).geometry.atlas) v hv _ measurable_const)
  have hPoints (x : X) (z : ℍ) : B x • z = p z x := by
    change (S x*A x*triangleCornerSL j) • z =
      S x • ((R x).geometry.atlas.chart (v x) • (triangleCornerSL j • z))
    rw [mul_smul,mul_smul,←mk_smul (A x),finiteOriginKleinChart_mk]
  have hRead (x : X) : idealCornerFromTwoPoints (p UpperHalfPlane.I x) (p z₂ x) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S x))
        (finiteOriginKleinTileCorner (t x) (R x) (v x,1) j) := by
    rw [←hPoints,←hPoints,idealCornerFromTwoPoints_smul]
    have hI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_zero_right]
    have hJ : triangleKleinCorner j ∈ closedBall (0:ℂ) 1 := by
      simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm j).le
    dsimp only [B]
    rw [slKleinAction_mul_closed _ _ hI,triangleCornerSL_klein_I,slKleinAction_mul_closed _ _ hJ]
    change _ = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S x))
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((1:SL(2,ℝ))*A x)) (triangleKleinCorner j))
    rw [one_mul]
  change Measurable (fun x => kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S x))
    (finiteOriginKleinTileCorner (t x) (R x) (v x,1) j))
  rw [←funext hRead]
  exact measurable_idealCornerFromTwoPoints.comp ((hp UpperHalfPlane.I).prodMk (hp z₂))

end WP.V5.Brownian.BC
