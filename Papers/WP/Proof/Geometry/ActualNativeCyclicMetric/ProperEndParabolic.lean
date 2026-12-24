import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndTopology
import Papers.WP.Proof.Geometry.ParabolicCylinder
import Papers.WP.Proof.Geometry.PoincareNearBoundary
import Papers.WP.Proof.Geometry.HoroballPeriodStrip
import Mathlib.Topology.Instances.AddCircle.Real

/-! In the genuine parabolic cyclic quotient a finite-area closed
noncompact region with compact frontier contains the entire high cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.CyclicMetric

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

private theorem parabolic_low_period_area_top (P g : SL(2,ℝ)) (q R : ℝ) (hq : q ≠ 0)
    (hform : inFrame P g = unipotent q ∨ inFrame P g = -unipotent q)
    [DiscreteTopology (Subgroup.zpowers g)] [IsCancelSMul (Subgroup.zpowers g) ℍ]
    {A : Set (OrbitSurface (Subgroup.zpowers g))}
    (hSub : ∀ z : ℍ, Real.log z.im < -R →
      OrbitSurface.projection (Subgroup.zpowers g) (P • z) ∈ A) :
    OrbitSurface.area (Subgroup.zpowers g) A = ⊤ := by
  let h := Real.exp (-R)
  let S := nearBoundaryRectangle 0 |q| h
  let T := (fun z : ℍ => P • z) '' S
  have hMeasS : MeasurableSet S :=
    (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
      ((isOpen_lt UpperHalfPlane.continuous_im continuous_const).measurableSet)
  have hMeasT : MeasurableSet T :=
    (Homeomorph.smul P).measurableEmbedding.measurableSet_image.mpr hMeasS
  have hV : volume S = ⊤ := volume_nearBoundaryRectangle 0 |q| h
    (abs_pos.mpr hq) (Real.exp_pos _)
  have hVol : volume T = ⊤ := by
    have hm : MeasurePreserving (fun z : ℍ => P • z) volume volume :=
      measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
    have he := hm.setLIntegral_comp_emb (Homeomorph.smul P).measurableEmbedding
      (fun _ => (1 : ℝ≥0∞)) S
    have he' : volume T = volume S := by
      simpa only [lintegral_one,Measure.restrict_apply_univ] using he.symm
    exact he'.trans hV
  have hPInj : InjOn (OrbitSurface.projection (Subgroup.zpowers g)) T := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    obtain ⟨u,hu⟩ := (OrbitSurface.projection_eq_iff _ _ _).mp he
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp u.property
    change (u : SL(2,ℝ)) • (P • z) = P • w at hu
    rw [←hn,framed_parabolic_zpow P g q hform] at hu
    have hzW := (isometry_smul ℍ P).injective hu
    have hR := congrArg UpperHalfPlane.re hzW
    simp only [UpperHalfPlane.vadd_re] at hR
    have hz1 : z.re ∈ Ico 0 |q| := by simpa only [zero_add] using hz.1
    have hw1 : w.re ∈ Ico 0 |q| := by simpa only [zero_add] using hw.1
    have h0 := integer_horizontal_reduce_unique q z.re hq n hz1
      (by simpa only [add_comm,hR] using hw1)
    simpa only [h0,Int.cast_zero,zero_mul,zero_vadd] using hu
  have hT : OrbitSurface.projection (Subgroup.zpowers g) '' T ⊆ A := by
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    apply hSub w
    have hUp : w.im < Real.exp (-R) := hw.2
    have he := (Real.log_lt_log_iff w.im_pos (Real.exp_pos (-R))).mpr hUp
    simpa only [Real.log_exp] using he
  have h := measure_mono (μ := OrbitSurface.area (Subgroup.zpowers g)) hT
  rw [OrbitSurface.area_image _ hMeasT hPInj,hVol] at h
  exact top_le_iff.mp h

theorem parabolic_cyclic_high_tail_of_finite_area
    (H : Subgroup SL(2,ℝ)) (P g : SL(2,ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P g = unipotent q ∨ inFrame P g = -unipotent q)
    (hH : H = Subgroup.zpowers g) [DiscreteTopology H] [IsCancelSMul H ℍ]
    {A : Set (OrbitSurface H)} (hA : IsClosed A)
    (hFront : IsCompact (frontier A)) (hN : ¬ IsCompact A)
    (hFin : OrbitSurface.area H A ≠ ⊤) :
    ∃ R : ℝ, ∀ z : ℍ, R < Real.log z.im → OrbitSurface.projection H (P • z) ∈ A := by
  subst H
  let w := AddCircle.homeomorphAddCircle q |q| hq (abs_ne_zero.mpr hq)
  let e := (parabolicQuotientHomeomorph P g q hform).trans
    ((Homeomorph.prodComm (AddCircle q) ℝ).trans (Homeomorph.prodCongr (Homeomorph.refl ℝ) w))
  let : Fact (0 < |q|) := ⟨abs_pos.mpr hq⟩
  have hEx (z : ℍ) : (e (OrbitSurface.projection (Subgroup.zpowers g) (P • z))).1 = Real.log z.im := by
    change (cuspCoordinates P (P • z)).2 = _
    change Real.log ((P⁻¹ • (P • z)).im) = _
    rw [inv_smul_smul]
  have hE : IsClosed (e '' A) := e.isClosedMap _ hA
  have hF : IsCompact (frontier (e '' A)) := e.image_frontier A ▸ hFront.image e.continuous
  have hNo : ¬IsCompact (e '' A) := fun h => hN (e.isEmbedding.isCompact_iff.mpr h)
  obtain ⟨R,_,hp | hn⟩ := compact_frontier_contains_cylinder_tail hE hF hNo
  · refine ⟨R,fun z hz => ?_⟩
    have hep : e (OrbitSurface.projection (Subgroup.zpowers g) (P • z)) ∈
        Ioi R ×ˢ (univ : Set (AddCircle |q|)) :=
      ⟨by rw [mem_Ioi,hEx]; exact hz,mem_univ _⟩
    obtain ⟨b,hb,he⟩ := hp hep
    exact e.injective he ▸ hb
  · apply (hFin (parabolic_low_period_area_top P g q R hq hform ?_)).elim
    intro z hz
    have hep : e (OrbitSurface.projection (Subgroup.zpowers g) (P • z)) ∈
        Iio (-R) ×ˢ (univ : Set (AddCircle |q|)) :=
      ⟨by rw [mem_Iio,hEx]; exact hz,mem_univ _⟩
    obtain ⟨b,hb,he⟩ := hn hep
    exact e.injective he ▸ hb

/-- The original full parabolic cylinder has infinite physical area. -/
theorem parabolic_cyclic_area_univ_eq_top (P g : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P g = unipotent q ∨ inFrame P g = -unipotent q)
    [DiscreteTopology (Subgroup.zpowers g)] [IsCancelSMul (Subgroup.zpowers g) ℍ] :
    OrbitSurface.area (Subgroup.zpowers g) univ = ⊤ :=
  parabolic_low_period_area_top P g q 0 hq hform (fun _ _ => mem_univ _)

end WP.V5.Stage1.CyclicMetric
