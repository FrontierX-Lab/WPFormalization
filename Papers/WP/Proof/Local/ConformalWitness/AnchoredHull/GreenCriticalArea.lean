import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenGradient
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

/-! Critical points of the genuine Green field are isolated and physically
null. Local constancy cannot hold near an original nonpole point in a
connected domain with the prescribed pole. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- A finite-domain harmonic Green function with its actual divergent pole
is nowhere locally constant on its punctured original domain. -/
theorem actual_green_not_locally_constant
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (q : OrbitSurface Γ) (hq : q ∈ U \ {o}) (a : ℝ) :
    ¬u =ᶠ[𝓝 q] fun _ => a := by
  intro hq'
  let O := U \ {o}
  let S := {p ∈ O | u =ᶠ[𝓝 p] fun _ => a}
  let F := realComplexLift Γ u
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun p hp => by
    filter_upwards [hO.mem_nhds hp.1, hp.2.eventually_nhds] with y hy hY
    exact ⟨hy,hY⟩
  have hOrigin : o ∉ closure S := by
    intro hc
    have hNear := hPole.eventually_gt_atTop a
    rw [eventually_nhdsWithin_iff] at hNear
    obtain ⟨p,hp,hpS⟩ := mem_closure_iff_nhds.mp hc _ hNear
    have hP : {q | u q = a} ∈ 𝓝 p := hpS.2
    have he : p ∈ {q | u q = a} := mem_of_mem_nhds hP
    exact (lt_irrefl a) (he ▸ hp hpS.1.2)
  have hCl (p : OrbitSurface Γ) (hp : p ∈ closure S) (hpO : p ∈ O) : p ∈ S := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
    let W := UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' O)
    have hW : IsOpen W := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
      (hO.preimage (OrbitSurface.continuous_projection Γ))
    have hz : (z : ℂ) ∈ W := ⟨z,hpO,rfl⟩
    obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hW (z : ℂ) hz
    let B := ball (z : ℂ) r
    let V := OrbitSurface.projection Γ '' (UpperHalfPlane.coe ⁻¹' B)
    have hV : IsOpen V := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
    have hzV : OrbitSurface.projection Γ z ∈ V := ⟨z,mem_ball_self hr,rfl⟩
    obtain ⟨p,hpV,hpS⟩ := mem_closure_iff_nhds.mp hp V (hV.mem_nhds hzV)
    obtain ⟨w,hw,rfl⟩ := hpV
    have hAna : AnalyticOnNhd ℝ F B := by
      intro y hy
      obtain ⟨v,hv,rfl⟩ := hBall hy
      exact HarmonicAt.analyticAt (hHarmonic v hv)
    have hPre : OrbitSurface.projection Γ ⁻¹' {p | u p = a} ∈ 𝓝 w :=
      (OrbitSurface.continuous_projection Γ).continuousAt.preimage_mem_nhds hpS.2
    have hLoc : F =ᶠ[𝓝 (w : ℂ)] fun _ => a := by
      filter_upwards [UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hPre]
        with y hy
      obtain ⟨v,hv,rfl⟩ := hy
      exact (realComplexLift_projection Γ u v).trans hv
    have hAll := hAna.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (z : ℂ) r).isPreconnected hw hLoc
    refine ⟨hpO, ?_⟩
    filter_upwards [hV.mem_nhds hzV] with p hp
    obtain ⟨v,hv,rfl⟩ := hp
    exact (realComplexLift_projection Γ u v).symm.trans (hAll hv)
  have hCover : U ⊆ S ∪ (closure S)ᶜ := by
    intro p hp
    by_cases hp' : p ∈ closure S
    · have hpo : p ≠ o := fun he => hOrigin (he ▸ hp')
      exact Or.inl (hCl p hp' ⟨hp,hpo⟩)
    · exact Or.inr hp'
  obtain ⟨p,_,hp,hp'⟩ := hConn S (closure S)ᶜ hS isClosed_closure.isOpen_compl hCover
    ⟨q,hq.1,⟨hq,hq'⟩⟩ ⟨o,ho,hOrigin⟩
  exact hp' (subset_closure hp)

private theorem complex_green_partial_zero_iff (D : ℂ →L[ℝ] ℝ) :
    ((D 1 : ℂ) - Complex.I * (D Complex.I : ℂ)) = 0 ↔ D = 0 := by
  constructor
  · intro h
    have ha : D 1 = 0 := by simpa using congrArg Complex.re h
    have hb : D Complex.I = 0 := by simpa using congrArg Complex.im h
    exact (complex_partial_eq_zero_iff D).mp (by simp [ha,hb])
  · rintro rfl
    simp

theorem greenGradientNorm_zero_iff_projection
    (Γ : Subgroup SL(2, ℝ)) (U : Set (OrbitSurface Γ)) (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U \ {o}) :
    greenGradientNorm Γ U o u hHarmonic (OrbitSurface.projection Γ z) = 0 ↔
      fderiv ℝ (realComplexLift Γ u) (z : ℂ) = 0 := by
  rw [greenGradientNorm_projection Γ U o u hHarmonic z hz]
  unfold complexGradientDensity
  let L := fderiv ℝ (realComplexLift Γ u) (z : ℂ)
  change Real.sqrt (z.im^2 * ((L 1)^2 + (L Complex.I)^2)) = 0 ↔ L = 0
  constructor
  · intro h
    have he := Real.sq_sqrt (show 0 ≤ z.im^2 * ((L 1)^2 + (L Complex.I)^2) by positivity)
    rw [h, zero_pow (by norm_num)] at he
    have hsum : (L 1)^2 + (L Complex.I)^2 = 0 :=
      (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ z.im_pos.ne')
    have ha : L 1 = 0 := by nlinarith [sq_nonneg (L Complex.I)]
    have hb : L Complex.I = 0 := by nlinarith [sq_nonneg (L 1)]
    exact (complex_partial_eq_zero_iff L).mp (by simp [ha,hb])
  · intro h
    rw [h]
    simp

/-- Every true interior critical point is isolated in the actual
punctured quotient. -/
theorem actual_green_critical_set_discrete
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) :
    IsDiscrete {q ∈ U \ {o} | greenGradientNorm Γ U o u hHarmonic q = 0} := by
  let O := U \ {o}
  let S := {q ∈ O | greenGradientNorm Γ U o u hHarmonic q = 0}
  let F := realComplexLift Γ u
  let P (v : ℂ) : ℂ := (fderiv ℝ F v 1 : ℂ) - Complex.I * (fderiv ℝ F v Complex.I : ℂ)
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro q hq
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  have hqO : OrbitSurface.projection Γ z ∈ O := hq.1
  have hAna : AnalyticAt ℂ P (z : ℂ) := HarmonicAt.analyticAt_complex_partial (hHarmonic z hqO)
  have hN : ¬P =ᶠ[𝓝 (z : ℂ)] 0 := by
    intro hZ
    let W := UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' O)
    have hW : IsOpen W := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
      ((hU.sdiff isClosed_singleton).preimage (OrbitSurface.continuous_projection Γ))
    have hzW : (z : ℂ) ∈ W := ⟨z,hqO,rfl⟩
    obtain ⟨r,hr,hSub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hW.mem_nhds hzW) hZ)
    let B := ball (z : ℂ) r
    have hDz (w : ℂ) (hw : w ∈ B) : DifferentiableAt ℝ F w := by
      obtain ⟨v,hv,rfl⟩ := (hSub hw).1
      exact (hHarmonic v hv).1.differentiableAt (by norm_num)
    have hBound (w : ℂ) (hw : w ∈ B) : ‖fderiv ℝ F w‖ ≤ 0 := by
      have hh := (complex_green_partial_zero_iff (fderiv ℝ F w)).mp (hSub hw).2
      simp [hh]
    let V := OrbitSurface.projection Γ '' (UpperHalfPlane.coe ⁻¹' B)
    have hV : IsOpen V := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
    have hVz : OrbitSurface.projection Γ z ∈ V := ⟨z,mem_ball_self hr,rfl⟩
    apply actual_green_not_locally_constant Γ U hU hConn o ho u hPole hHarmonic
      (OrbitSurface.projection Γ z) hqO (F (z : ℂ))
    filter_upwards [hV.mem_nhds hVz] with p hp
    obtain ⟨v,hv,rfl⟩ := hp
    have hMean := (convex_ball (z : ℂ) r).norm_image_sub_le_of_norm_fderiv_le
      hDz hBound (mem_ball_self hr) hv
    have hE : F (v : ℂ) = F (z : ℂ) := sub_eq_zero.mp
      (norm_eq_zero.mp (le_antisymm (by simpa using hMean) (norm_nonneg _)))
    exact (realComplexLift_projection Γ u v).symm.trans hE
  have hIso := hAna.eventually_eq_zero_or_eventually_ne_zero.resolve_left hN
  rw [eventually_nhdsWithin_iff] at hIso
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff.mp hIso
  let V := OrbitSurface.projection Γ '' (UpperHalfPlane.coe ⁻¹' ball (z : ℂ) r)
  have hV : IsOpen V := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
  refine ⟨V,hV,?_⟩
  ext p
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,hwS⟩
    have hD := (greenGradientNorm_zero_iff_projection Γ U o u hHarmonic w hwS.1).mp hwS.2
    have hE := (complex_green_partial_zero_iff (fderiv ℝ F (w : ℂ))).mpr hD
    have hEq : (w : ℂ) = (z : ℂ) := by
      by_contra hn
      exact hBall hw hn hE
    exact congrArg (OrbitSurface.projection Γ) (UpperHalfPlane.coe_injective hEq)
  · rintro rfl
    exact ⟨⟨z,mem_ball_self hr,rfl⟩,hq⟩

/-- A singleton has zero physical area on the actual quotient. -/
theorem native_quotient_area_singleton_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : OrbitSurface Γ) :
    OrbitSurface.area Γ {o} = 0 := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ o
  rw [OrbitSurface.area_apply Γ (measurableSet_singleton _)]
  have hOrbit : OrbitSurface.projection Γ ⁻¹' {OrbitSurface.projection Γ z} ⊆
      range (fun a : Γ => a • z) := by
    intro w hw
    exact (OrbitSurface.projection_eq_iff Γ z w).mp (show OrbitSurface.projection Γ w = _ from hw).symm
  have hz (p : ℍ) : (volume : Measure ℍ) {p} = 0 := by
    rw [UpperHalfPlane.volume_eq_lintegral, image_singleton]
    simp
  let : NullSingletonClass (volume : Measure ℍ) := ⟨hz⟩
  exact measure_mono_null (inter_subset_left.trans hOrbit) ((countable_range _).measure_zero _)

/-- The genuine critical set in the original punctured Green domain has
zero physical area. -/
theorem actual_green_critical_set_area_zero
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hConn : IsPreconnected U)
    (o : OrbitSurface Γ) (ho : o ∈ U) (u : OrbitSurface Γ → ℝ)
    (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) :
    OrbitSurface.area Γ {q ∈ U \ {o} | greenGradientNorm Γ U o u hHarmonic q = 0} = 0 := by
  let : NullSingletonClass (OrbitSurface.area Γ) := ⟨native_quotient_area_singleton_zero Γ⟩
  have hD := actual_green_critical_set_discrete Γ U hU hConn o ho u hPole hHarmonic
  exact ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hD).measure_zero _

end WP.V5.Local.ConformalWitness.AnchoredHull
