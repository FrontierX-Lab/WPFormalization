import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullFanPeriodGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRoofTriangleCover

/-! The unrestricted physical roof projects to a positive Voronoi polygon or to
an actual retained-cusp period triangle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Local.BorderedWP.TraceCoordinates

namespace WP.V5.Brownian.BC

set_option maxHeartbeats 1200000 in
-- The positive and null branches both retain the literal support contact set.
/-- Every finite point projects either into the positive polygon of an actual
three-contact center or into a retained cusp's true period fan. -/
theorem actual_origin_positive_or_period_roof_quotient_cover
    {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area S.lift.group univ ≠ ⊤) (z : ℍ) :
    let Γ := S.lift.group
    let P := S.atlas.scaling (S.labels i)
    let W := originKleinBoundaryWeight Γ P
    (∃ w : ℍ, ActualOriginThreeNearest Γ P w ∧ klein z ∈ actualOriginPositiveFace Γ P w) ∨
    (∃ (j : Fin n) (s a b : ℝ) (w : ℍ),
      let A := S.atlas.scaling (S.labels j)
      let E := actualOriginNullContactAbscissas Γ P A s
      let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I
      j ≠ i ∧ 0 < s ∧ (∀ u : ℂ, ‖u‖ = 1 → W u ≤ s * (1 - (v * star u).re)) ∧
      AdjacentKleinFanPair E a b ∧ a ∈ Ico (0 : ℝ) 1 ∧
      klein w ∈ actualOriginFramedFanTriangle A a b ∧
      OrbitSurface.projection Γ w = OrbitSurface.projection Γ z) := by
  intro Γ P W
  let _ : DiscreteTopology Γ := S.discrete
  let _ : IsCancelSMul Γ ℍ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  obtain ⟨x,y,t,a,b,c,hX,ha,hb,hc,hABC,hTri,_⟩ :=
    actual_cofinite_origin_roof_triangle_cover Γ hf P p hp hP (klein z) (klein_norm_lt_one z)
  let X (u : ℂ) := x + y * u.re + t * u.im
  let C := {u | ‖u‖ = 1 ∧ W u = X u}
  let L : ℂ := ⟨y,t⟩
  have hHull : klein z ∈ convexHull ℝ C := (convexHull_mono (show ({a,b,c} : Set ℂ) ⊆ C from by
    rintro u (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hc)) hTri
  have hAff (u : ℂ) : X u = x + (L * star u).re := by
    simp only [X,L,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hMaj (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ x + (L * star u).re :=
    (hX u hu).trans_eq (hAff u)
  have hxB : ‖L‖ ≤ x := klein_affine_slope_le_of_nonnegative_boundary x L
    (fun u hu => (originKleinBoundaryWeight_nonneg Γ P u).trans (hMaj u hu))
  have hx : 0 < x := by
    apply lt_of_le_of_ne ((norm_nonneg _).trans hxB)
    intro h
    have hL : L = 0 := norm_eq_zero.mp (le_antisymm (h ▸ hxB) (norm_nonneg _))
    have hZero (u : ℂ) : X u = 0 := by rw [hAff,hL,←h,zero_mul,Complex.zero_re,zero_add]
    let u := originKleinPole (P⁻¹ * ((1⁻¹ : Γ) : SL(2, ℝ)))
    have hW : 0 < W u := by
      change 0 < originKleinBoundaryWeight Γ P
        (originKleinPole (P⁻¹ * ((1⁻¹ : Γ) : SL(2, ℝ))))
      rw [originKleinBoundaryWeight_at_site Γ P p hp hP (1 : Γ)]
      exact originKleinDecoration_pos _
    exact hW.not_ge ((hX u (originKleinPole_norm _)).trans_eq (hZero u))
  have hE : (fun u => x + (L * star u).re) = X := funext fun u => (hAff u).symm
  rcases actual_origin_affine_majorant_finite_or_other_cusp Γ hf P p hp hP x L hx hMaj with
    ⟨w,h,hh,hP'⟩ | ⟨g,Q,d,hg,hd,hQ,hV,hP'⟩
  · left
    have hPlane : X = originKleinSupportPlane w h := hE.symm.trans hP'
    have hSupp (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ originKleinSupportPlane w h u :=
      (hX u hu).trans_eq (congrFun hPlane u)
    let M (f : Γ) := P⁻¹ * ((f⁻¹ : Γ) : SL(2, ℝ))
    have hEqual : C = {u | ∃ f : Γ, originKleinPole (M f) = u ∧ ActualOriginNearest Γ P w f} := by
      change {u | ‖u‖ = 1 ∧ W u = X u} = _
      rw [hPlane]
      exact actual_origin_positive_support_contacts_eq_nearest Γ P p hp hP w h hh hSupp
        ⟨a,ha.1,ha.2.trans (congrFun hPlane a)⟩
    have hDistinct : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      refine ⟨?_,?_,?_⟩ <;> intro h <;> subst_vars <;> simp [orient] at hABC
    have hCentre : ActualOriginThreeNearest Γ P w := by
      change a ∈ C at ha
      change b ∈ C at hb
      change c ∈ C at hc
      rw [hEqual] at ha hb hc
      obtain ⟨f,hf,hnf⟩ := ha
      obtain ⟨g,hg,hng⟩ := hb
      obtain ⟨k,hk,hnk⟩ := hc
      refine ⟨f,g,k,hnf,hng,hnk,?_,?_,?_⟩
      · change originKleinPole (M f) ≠ originKleinPole (M g)
        rw [hf,hg]
        exact hDistinct.1
      · change originKleinPole (M f) ≠ originKleinPole (M k)
        rw [hf,hk]
        exact hDistinct.2.1
      · change originKleinPole (M g) ≠ originKleinPole (M k)
        rw [hg,hk]
        exact hDistinct.2.2
    refine ⟨w,hCentre,?_⟩
    rw [hEqual] at hHull
    apply convexHull_mono _ hHull
    rintro u ⟨f,hf,hnf⟩
    exact ⟨f,hf.symm,hnf⟩
  · right
    obtain ⟨f,Q',hf',hQ',hPole⟩ := actual_origin_parabolic_unit_frame_same_pole Γ g hg Q d hd hQ
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q')
    let v := K Complex.I
    have hNull : X = fun u => x * (1 - (v * star u).re) := by
      change X = fun u => x * (1 - (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q')
        Complex.I * star u).re)
      rw [hPole]
      exact hE.symm.trans hP'
    have hNullSupp (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ x * (1 - (v * star u).re) :=
      (hX u hu).trans_eq (congrFun hNull u)
    change klein z ∈ convexHull ℝ {u | ‖u‖ = 1 ∧ W u = X u} at hHull
    rw [hNull] at hHull
    obtain ⟨j,s,a,b,w,hji,hs,hMaj,ha,hb,hab,hAdj,hPer,hTri,hProj⟩ :=
      actual_origin_labelled_null_hull_projects_to_period_triangle S i f Q' x hx hf' hQ' z
        hNullSupp hHull
    exact ⟨j,s,a,b,w,hji,hs,hMaj,⟨ha,hb,hab,hAdj⟩,hPer,hTri,hProj⟩

end WP.V5.Brownian.BC
