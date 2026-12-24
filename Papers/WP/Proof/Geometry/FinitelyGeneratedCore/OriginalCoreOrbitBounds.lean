import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.GeodesicBoundary
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.UniformCuspSupport
import Papers.WP.Proof.Geometry.ActualCarrierCore.HullInvariant

/-! Closed geometric bounds on the actual orbit constrain the original axis hull. -/

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Stage1.CarrierHull
open WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.FiniteCut

private def scaledHeight (z : ℍ) : ℝ := 2 * z.im / kleinDenom z

private theorem scaledHeight_pos (z : ℍ) : 0 < scaledHeight z :=
  div_pos (mul_pos (by norm_num) z.im_pos) (kleinDenom_pos z)

private theorem klein_normSq_add_height_sq (z : ℍ) :
    Complex.normSq (klein z) + (scaledHeight z)^2 = 1 := by
  have h := klein_normSq_identity z
  unfold scaledHeight
  rw [show (2 * z.im / kleinDenom z)^2 = 4 * z.im^2 / kleinDenom z^2 by ring]
  linarith

/-- A closed geodesically convex region containing a whole actual orbit
contains the original group’s genuine axial hull. The region itself
need not be invariant. -/
theorem original_core_subset_closed_convex_of_orbit_subset
    (Γ : Subgroup PSL2) (o : ℍ) (C : Set ℍ) (hC : IsClosed C)
    (hConv : GeodesicallyConvex C) (hOrbit : ∀ g : Γ, g • o ∈ C) :
    coreDomain Γ ⊆ C := by
  let W := MulAction.orbit Γ o
  let H := closedGeodesicHull W
  have hW : W ⊆ C := by
    rintro _ ⟨g,rfl⟩
    exact hOrbit g
  have hIn (g : Γ) (z : ℍ) (hz : z ∈ H) : (g : PSL2) • z ∈ H := by
    apply hull_map_mem W (fun x => (g : PSL2) • x) (isometry_smul ℍ (g : PSL2)) _ hz
    rintro _ ⟨a,rfl⟩
    refine ⟨g*a,?_⟩
    change ((g*a : Γ) : PSL2) • o = (g : PSL2) • ((a : PSL2) • o)
    rw [Subgroup.coe_mul,mul_smul]
  exact (coreDomain_subset_invariant_convex Γ H (hull_closed W) (hull_convex W)
    ⟨o,hull_contains W (MulAction.mem_orbit_self o)⟩ hIn).trans
    (hull_minimal W C hC hConv hW)

/-- In the actual Klein disk, the bound by the scaled height is a
projection of a convex subset of the Euclidean ball in one higher
dimension. This gives geodesic convexity of signed frame bounds. -/
private theorem geodesic_convex_scaledHeight_le
    (f : ℂ →ᴬ[ℝ] ℝ) {c : ℝ} (hc : 0 ≤ c) :
    GeodesicallyConvex {z : ℍ | f (klein z) ≤ c * scaledHeight z} := by
  let C := {z : ℍ | f (klein z) ≤ c * scaledHeight z}
  let K := {w : ℂ | w ∈ ball (0 : ℂ) 1 ∧ ∃ t : ℝ,
    0 ≤ t ∧ Complex.normSq w + t^2 ≤ 1 ∧ f w ≤ c*t}
  have hK : klein '' C = K := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨by simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z,
        scaledHeight z,(scaledHeight_pos z).le,(klein_normSq_add_height_sq z).le,hz⟩
    · rintro ⟨hw,t,ht,hSq,hf⟩
      let z := kleinHomeomorph.symm ⟨w,hw⟩
      have hZ : klein z = w := congrArg Subtype.val
        (kleinHomeomorph.apply_symm_apply ⟨w,hw⟩)
      have hT : t ≤ scaledHeight z := by
        apply (sq_le_sq₀ ht (scaledHeight_pos z).le).mp
        have he := klein_normSq_add_height_sq z
        rw [hZ] at he
        linarith only [he,hSq]
      refine ⟨z,?_ ,hZ⟩
      change f (klein z) ≤ c * scaledHeight z
      rw [hZ]
      exact hf.trans (mul_le_mul_of_nonneg_left hT hc)
  apply geodesicallyConvex_of_klein_convex
  change Convex ℝ (klein '' C)
  rw [hK]
  rintro x ⟨hx,s,hs,hXs,hfs⟩ y ⟨hy,t,ht,hYt,hft⟩ a b ha hb hab
  refine ⟨(convex_ball _ _) hx hy ha hb hab,a*s+b*t,by positivity,?_ ,?_⟩
  · have hN : Complex.normSq (a • x + b • y) + (a*s+b*t)^2 =
        a * (Complex.normSq x + s^2) + b * (Complex.normSq y + t^2) -
        a*b*((x.re-y.re)^2+(x.im-y.im)^2+(s-t)^2) := by
      simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.smul_re,
        Complex.smul_im,smul_eq_mul]
      rw [show b = 1-a by linarith]
      ring
    have hPos : 0 ≤ a*b*((x.re-y.re)^2+(x.im-y.im)^2+(s-t)^2) := by positivity
    rw [hN]
    linarith only [mul_le_mul_of_nonneg_left hXs ha,
      mul_le_mul_of_nonneg_left hYt hb, hPos, hab]
  · have hA : a = 1-b := by linarith
    have hLin : a • x + b • y = AffineMap.lineMap x y b := by
      rw [AffineMap.lineMap_apply_module,hA]
    have hfLin := f.toAffineMap.apply_lineMap x y b
    rw [hLin]
    change f.toAffineMap (AffineMap.lineMap x y b) ≤ c*(a*s+b*t)
    rw [hfLin,AffineMap.lineMap_apply_module,←hA]
    simp only [smul_eq_mul]
    calc
      a * f x + b * f y ≤ a * (c * s) + b * (c * t) :=
        add_le_add (mul_le_mul_of_nonneg_left hfs ha) (mul_le_mul_of_nonneg_left hft hb)
      _ = c * (a * s + b * t) := by ring

/-- A unilateral bounded-distance side of the imaginary geodesic is
geodesically convex in the original upper-half-plane metric. -/
theorem geodesic_convex_signed_frame_bound {c : ℝ} (hc : 0 ≤ c) :
    GeodesicallyConvex {z : ℍ | z.re ≤ c*z.im} := by
  have he : {z : ℍ | z.re ≤ c*z.im} =
      {z : ℍ | Complex.reCLM.toContinuousAffineMap (klein z) ≤ c * scaledHeight z} := by
    ext z
    change z.re ≤ c*z.im ↔ 2*z.re / kleinDenom z ≤ c * (2*z.im / kleinDenom z)
    rw [←mul_div_assoc,mul_left_comm c 2,div_le_div_iff_of_pos_right (kleinDenom_pos z)]
    exact (mul_le_mul_iff_of_pos_left (by norm_num : (0:ℝ)<2)).symm
  rw [he]
  exact geodesic_convex_scaledHeight_le Complex.reCLM.toContinuousAffineMap hc

/-- An actual bound on the signed normal coordinate throughout an orbit
is inherited by the whole original axial convex core. -/
theorem framed_orbit_bound_holds_on_original_core
    (Γ : Subgroup PSL2) (o : ℍ) (P : SL(2, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (hOrb : ∀ g : Γ, (P⁻¹ • (g • o)).re ≤ c*(P⁻¹ • (g • o)).im)
    {z : ℍ} (hz : z ∈ coreDomain Γ) : (P⁻¹ • z).re ≤ c*(P⁻¹ • z).im := by
  let C := {w : ℍ | w.re ≤ c*w.im}
  have hC : IsClosed C := isClosed_le UpperHalfPlane.continuous_re
    (continuous_const.mul UpperHalfPlane.continuous_im)
  exact original_core_subset_closed_convex_of_orbit_subset Γ o ((fun w => P⁻¹ • w) ⁻¹' C)
    (hC.preimage (isometry_smul ℍ P⁻¹).continuous)
    (geodesicallyConvex_smul_preimage C (geodesic_convex_signed_frame_bound hc) P⁻¹)
    hOrb hz

/-- The other unilateral signed side satisfies the same convexity
property in the original upper-half-plane coordinate. -/
theorem geodesic_convex_negative_frame_bound {c : ℝ} (hc : 0 ≤ c) :
    GeodesicallyConvex {z : ℍ | -z.re ≤ c*z.im} := by
  let f := -Complex.reCLM.toContinuousAffineMap
  have he : {z : ℍ | -z.re ≤ c*z.im} =
      {z : ℍ | f (klein z) ≤ c * scaledHeight z} := by
    ext z
    change -z.re ≤ c*z.im ↔ -(2*z.re / kleinDenom z) ≤ c * (2*z.im / kleinDenom z)
    rw [←neg_div,←mul_div_assoc,mul_left_comm c 2,div_le_div_iff_of_pos_right (kleinDenom_pos z)]
    rw [←mul_neg]
    exact (mul_le_mul_iff_of_pos_left (by norm_num : (0:ℝ)<2)).symm
  rw [he]
  exact geodesic_convex_scaledHeight_le f hc

/-- The same whole orbit argument controls the opposite signed normal
coordinate on the original axial convex core. -/
theorem opposite_framed_orbit_bound_holds_on_original_core
    (Γ : Subgroup PSL2) (o : ℍ) (P : SL(2, ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (hOrb : ∀ g : Γ, -(P⁻¹ • (g • o)).re ≤ c*(P⁻¹ • (g • o)).im)
    {z : ℍ} (hz : z ∈ coreDomain Γ) : -(P⁻¹ • z).re ≤ c*(P⁻¹ • z).im := by
  let C := {w : ℍ | -w.re ≤ c*w.im}
  have hC : IsClosed C := isClosed_le UpperHalfPlane.continuous_re.neg
    (continuous_const.mul UpperHalfPlane.continuous_im)
  exact original_core_subset_closed_convex_of_orbit_subset Γ o ((fun w => P⁻¹ • w) ⁻¹' C)
    (hC.preimage (isometry_smul ℍ P⁻¹).continuous)
    (geodesicallyConvex_smul_preimage C (geodesic_convex_negative_frame_bound hc) P⁻¹)
    hOrb hz

/-- In the true upper half-plane the horoball above a given height is
geodesically convex, including its actual horizontal boundary. -/
theorem geodesic_convex_upper_height (Y : ℝ) :
    GeodesicallyConvex {z : ℍ | Y ≤ z.im} := by
  let f : ℂ →ᴬ[ℝ] ℝ := Y •
    (ContinuousAffineMap.const ℝ ℂ (1 : ℝ) - Complex.imCLM.toContinuousAffineMap)
  have hSet : {z : ℍ | Y ≤ z.im} = {z : ℍ | f (klein z) ≤ 1 * scaledHeight z} := by
    ext z
    have hIm : 1 - (klein z).im = 2 / kleinDenom z := by
      change 1 - ((z.re^2 + z.im^2 - 1)/kleinDenom z) = _
      field_simp [(kleinDenom_pos z).ne']
      unfold kleinDenom
      ring
    change Y ≤ z.im ↔ Y * (1 - (klein z).im) ≤ 1 * (2*z.im/kleinDenom z)
    rw [hIm,one_mul,←mul_div_assoc,div_le_div_iff_of_pos_right (kleinDenom_pos z),mul_comm Y 2]
    exact (mul_le_mul_iff_of_pos_left (by norm_num : (0:ℝ)<2)).symm
  rw [hSet]
  exact geodesic_convex_scaledHeight_le f (by norm_num)

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.ParabolicCoreTailClassical

/-- The actual axial hull of a noncyclic group has arbitrarily low
points in every original parabolic frame. -/
theorem original_core_has_arbitrarily_low_points
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hnc : ¬ IsCyclic Γ) (P : SL(2, ℝ)) {Y : ℝ} (hY : 0 < Y) :
    ∃ z ∈ coreDomain Γ, (P⁻¹ • z).im < Y := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  have hncSL : ¬ IsCyclic l.group := fun h => hnc (l.equivalence.isCyclic.mp h)
  obtain ⟨δ,hδ⟩ := exists_actual_hyperbolic_of_noncyclic l.group hncSL
  let g := l.equivalence δ
  let Q := Classification.conjugator δ.val hδ
  let a := conjugateAxis Q
  have hTrans (t : ℝ) : (g : PSL2) • a t = a (t + translationLength δ.val) := by
    change (l.equivalence δ).val • a t = _
    rw [← l.projects δ]
    exact Classification.hyperbolicAxis_translates δ.val hδ t
  have hLine : range a ⊆ coreDomain Γ := by
    have hi : Isometry a := isometry_conjugateAxis Q
    have hlen := Classification.translationLength_pos δ.val hδ
    rw [← axisSet_eq_range g.val a hi (translationLength δ.val) hlen hTrans]
    exact axisSet_subset_core Γ g.val g.property ⟨a,hi,_,hlen,hTrans⟩
  obtain ⟨t,ht⟩ := conjugateAxis_has_small_height (P⁻¹ * Q) hY
  exact ⟨a t,hLine (mem_range_self t),by simpa only [a,conjugateAxis,mul_smul] using ht⟩

/-- No fixed positive-height horoball can contain the whole original
orbit of a noncyclic group, also after any real coordinate change. -/
theorem original_orbit_not_contained_in_high_horoball
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hnc : ¬ IsCyclic Γ) (o : ℍ) (P : SL(2, ℝ)) {Y : ℝ} (hY : 0 < Y) :
    ∃ g : Γ, (P⁻¹ • (g • o)).im < Y := by
  by_contra! hOrb
  let C := {w : ℍ | Y ≤ w.im}
  have hC : IsClosed C := isClosed_le continuous_const UpperHalfPlane.continuous_im
  have hBound := original_core_subset_closed_convex_of_orbit_subset Γ o ((fun w => P⁻¹ • w) ⁻¹' C)
    (hC.preimage (isometry_smul ℍ P⁻¹).continuous)
    (geodesicallyConvex_smul_preimage C (geodesic_convex_upper_height Y) P⁻¹) hOrb
  obtain ⟨z,hz,ht⟩ := original_core_has_arbitrarily_low_points Γ l hnc P hY
  exact ht.not_ge (hBound hz)

end WP.V5.Stage1.FGCore
