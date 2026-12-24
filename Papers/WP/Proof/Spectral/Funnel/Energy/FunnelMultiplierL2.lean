import Papers.WP.Proof.Spectral.Funnel.Energy.SurfaceRadialCutoff
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorDistance
import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.FiniteActualIntegrals

/-! Bounded physical radial multiplication on the true quotient area.
The estimates use the same single embedded physical period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel ConvexDomain Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.MovingArea
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul ↥Γ ℍ] in
/-- The literal angular seam is one and the same quotient point; hence
closing the angular interval does not change the projected radial region. -/
theorem projection_fermi_closed_angle_subset
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (J : Set ℝ) :
    OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
      (J ×ˢ Icc (0 : ℝ) 1)) ⊆
    OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
      (J ×ˢ Ico (0 : ℝ) 1)) := by
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  rcases hp.2.2.lt_or_eq with hlt | heq
  · exact ⟨E.symm p,⟨p,⟨hp.1,⟨hp.2.1,hlt⟩⟩,rfl⟩,rfl⟩
  · have hOne : E.symm p = γ • E.symm (p.1,0) := by
      apply E.injective
      change E (E.symm p) = E ((γ : SL(2, ℝ)) • E.symm (p.1,0))
      have h := axialFermiChart_zpow (γ : SL(2, ℝ)) hγ 1 (E.symm (p.1,0))
      change E ((γ : SL(2, ℝ)) ^ (1 : ℤ) • E.symm (p.1,0)) =
        ((E (E.symm (p.1,0))).1, (E (E.symm (p.1,0))).2 + ((1 : ℤ) : ℝ)) at h
      simp only [zpow_one, Int.cast_one, E.apply_symm_apply, zero_add] at h
      rw [E.apply_symm_apply]
      exact (show p = (p.1,1) from Prod.ext rfl heq).trans h.symm
    refine ⟨E.symm (p.1,0),⟨(p.1,0),⟨hp.1,le_rfl,zero_lt_one⟩,rfl⟩,?_⟩
    change OrbitSurface.projection Γ (E.symm (p.1,0)) = OrbitSurface.projection Γ (E.symm p)
    rw [hOne, OrbitSurface.projection_smul]

omit [IsCancelSMul ↥Γ ℍ] in
/-- The physical cutoff is measurable, bounded, and equal to one off any
radial tail in which it is allowed to change. -/
theorem actual_funnel_radial_multiplier_properties
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hBound : ∀ r, |χ r| ≤ 1)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let T := actualFunnelRadialCutoff Γ γ hγ χ
    Measurable T ∧ (∀ x, |T x| ≤ 1) ∧
      ∀ a : ℝ, (∀ r < a, χ r = 1) →
        ∀ x ∉ OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
          (Ici a ×ˢ Ico (0 : ℝ) 1)), T x = 1 := by
  dsimp only
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let S := Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1
  let p (x : S) := OrbitSurface.projection Γ (e x.val)
  let f (x : S) := χ x.val.1
  let T := actualFunnelRadialCutoff Γ γ hγ χ
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ico
  have hpC : Continuous p :=
    (OrbitSurface.continuous_projection Γ).comp (e.continuous.comp continuous_subtype_val)
  have hpI : Injective p := by
    intro x y hxy
    apply Subtype.ext (e.injective _)
    exact hinj ⟨_, x.property, rfl⟩ ⟨_, y.property, rfl⟩ hxy
  have hpE : MeasurableEmbedding p := by
    refine ⟨hpI, hpC.measurable, ?_⟩
    intro W hW
    have hh := (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hW
    have hImg := hh.image_of_continuousOn_injOn
      ((OrbitSurface.continuous_projection Γ).comp e.continuous).continuousOn (by
        intro x hx y hy hxy
        obtain ⟨x', _, rfl⟩ := hx
        obtain ⟨y', _, rfl⟩ := hy
        exact congrArg Subtype.val (hpI hxy))
    rwa [Set.image_image] at hImg
  have hT : Measurable T := hpE.measurable_extend
    (hχ.comp (measurable_fst.comp measurable_subtype_coe)) measurable_const
  have hOn (x : S) : T (p x) = f x := hpI.extend_apply f (fun _ => 1) x
  have hOff (x : ActualPDE.Surface Γ) (hx : x ∉ range p) : T x = 1 :=
    Function.extend_apply' f (fun _ => 1) x hx
  refine ⟨hT,fun x => ?_, fun a ha x hx => ?_⟩
  · change |T x| ≤ 1
    by_cases h : x ∈ range p
    · obtain ⟨z,rfl⟩ := h
      rw [hOn]
      exact hBound _
    · simp only [hOff x h, abs_one, le_rfl]
  · change T x = 1
    by_cases h : x ∈ range p
    · obtain ⟨z,rfl⟩ := h
      rw [hOn]
      apply ha
      by_contra! hz
      exact hx ⟨e z.val,⟨z.val,⟨hz,z.property.2⟩,rfl⟩,rfl⟩
    · exact hOff x h

/-- Multiplication by a bounded physical radial cutoff is a contraction
on the literal quotient area norm. -/
theorem actual_funnel_radial_multiplier_L2
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hBound : ∀ r, |χ r| ≤ 1)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ)) :
    let w (x : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ x • u x
    ∃ hw : MemLp w 2 (OrbitSurface.area Γ), ‖hw.toLp w‖ ≤ ‖hu.toLp u‖ := by
  dsimp only
  let T := actualFunnelRadialCutoff Γ γ hγ χ
  let w (x : ActualPDE.Surface Γ) := T x • u x
  let μ := OrbitSurface.area Γ
  obtain ⟨hT,hTB,_⟩ := actual_funnel_radial_multiplier_properties Γ γ hγ χ hχ hBound hinj
  have hM : AEStronglyMeasurable w μ := hT.aestronglyMeasurable.smul hu.aestronglyMeasurable
  have huInt := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hLe (x : ActualPDE.Surface Γ) : ‖w x‖ ^ 2 ≤ ‖u x‖ ^ 2 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    have hSq := pow_le_pow_left₀ (abs_nonneg _) (hTB x) 2
    simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right hSq (sq_nonneg ‖u x‖)
  have hwInt : Integrable (fun x => ‖w x‖ ^ 2) μ := by
    apply huInt.mono' (hM.norm.pow 2)
    filter_upwards with x
    change ‖‖w x‖ ^ 2‖ ≤ ‖u x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hLe x
  have hw := (memLp_two_iff_integrable_sq_norm hM).mpr hwInt
  refine ⟨hw,?_⟩
  have hSq : ‖hw.toLp w‖ ^ 2 ≤ ‖hu.toLp u‖ ^ 2 := by
    rw [norm_toLp_sq_eq_integral, norm_toLp_sq_eq_integral]
    exact integral_mono hwInt huInt hLe
  by_contra! h
  exact (not_lt_of_ge hSq) (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0))

/-- A radial multiplier constant near the core is continuous across the
genuine cuff, including the two complete native cusp ends. -/
theorem actual_funnel_radial_multiplier_continuous
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (a : ℝ) (ha : 0 < a)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (hBound : ∀ r, |χ r| ≤ 1)
    (hNear : ∀ r ≤ a, χ r = 1) :
    Continuous (actualFunnelRadialCutoff Γ γ hγ χ) := by
  let T := actualFunnelRadialCutoff Γ γ hγ χ
  let π := OrbitSurface.projection Γ
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let B := π '' (E.symm '' (Ici a ×ˢ Ico (0 : ℝ) 1))
  have hOne : ∀ x ∉ B, T x = 1 :=
    (actual_funnel_radial_multiplier_properties Γ γ hγ χ hχ.measurable hBound hinj).2.2 a
      (fun r hr => hNear r hr.le)
  apply (OrbitSurface.continuous_iff Γ T).mpr
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ C
  · have hNearZ : ∀ᶠ y in 𝓝 z, dist (π y) (π z) < a := by
      have hCont : Continuous (fun y => dist (π y) (π z)) :=
        (OrbitSurface.continuous_projection Γ).dist continuous_const
      exact hCont.continuousAt (gt_mem_nhds (by simpa only [dist_self] using ha))
    have he : T ∘ π =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hNearZ] with y hy
      change T (π y) = 1
      apply hOne
      rintro ⟨p,⟨q,hq,rfl⟩,hp⟩
      have hr : 0 < (E (E.symm q)).1 := by rw [E.apply_symm_apply]; exact ha.trans_le hq.1
      have hD := exterior_fermi_radial_le_quotient_distance_to_core Γ C hconv hInv o ho γ hγ
        hAxis hSide (E.symm q) z hr hz
      change (E (E.symm q)).1 ≤ dist (π (E.symm q)) (π z) at hD
      rw [E.apply_symm_apply,hp] at hD
      exact hy.not_ge (hq.1.trans hD)
    exact continuousAt_const.congr_of_eventuallyEq he
  · have hz' : π z ∉ imageDomain Γ C := by
      intro h
      apply hz
      rw [← preimage_imageDomain Γ C hInv]
      exact h
    obtain ⟨y,⟨q,hq,rfl⟩,hy⟩ := hCover hz'
    obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ z (E.symm q)).mp hy.symm
    have hR : 0 < (E (δ • z)).1 := by
      rw [hδ,E.apply_symm_apply]
      exact hq.1
    have hc : Continuous (fun x : ℍ => (E (δ • x)).1) :=
      (E.continuous.comp (isometry_smul ℍ (δ : SL(2, ℝ))).continuous).fst
    have he : T ∘ π =ᶠ[𝓝 z] fun x => χ (E (δ • x)).1 := by
      filter_upwards [hc.continuousAt (Ioi_mem_nhds hR)] with x hx
      change T (OrbitSurface.projection Γ x) = _
      rw [← OrbitSurface.projection_smul Γ δ x]
      exact actualFunnelRadialCutoff_pullback Γ γ hγ χ hinj (δ • x) hx
    exact (hχ.comp hc).continuousAt.congr_of_eventuallyEq he

end WP.V5.Spectral.FunnelModes
