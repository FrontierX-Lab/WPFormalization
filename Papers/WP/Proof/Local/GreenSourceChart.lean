import Papers.WP.Proof.Local.GreenEuclideanPair
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenUnitSource
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DiscGreenField
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCoreIntegration
import Batteries.Tactic.OpenPrivate

/-! Transport a compactly supported test and its polarized gradient integral
through one injective chart of the original upper half-plane quotient. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem chart_open_embedding {B : Set ℍ} (hB : IsOpen B) (hi : InjOn π₀ B) :
    Topology.IsOpenEmbedding (π₀ ∘ (Subtype.val : B → ℍ)) := by
  refine .of_continuous_injective_isOpenMap
    ((OrbitSurface.continuous_projection Γ).comp continuous_subtype_val)
    (fun x y h => Subtype.ext (hi x.property y.property h)) ?_
  exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.comp
    hB.isOpenEmbedding_subtypeVal.isOpenMap

theorem green_chart_integral {B : Set ℍ} (hB : IsOpen B) (hi : InjOn π₀ B)
    (f : OrbitSurface Γ → ℝ) :
    (∫ q in π₀ '' B, f q ∂OrbitSurface.area Γ) = ∫ z in B, f (π₀ z) := by
  have he : (OrbitSurface.area Γ).restrict (π₀ '' B) = (volume.restrict B).map π₀ := by
    ext s hs
    have hm := (OrbitSurface.continuous_projection Γ).measurable
    rw [Measure.restrict_apply hs, Measure.map_apply hm hs,
      Measure.restrict_apply (hm hs), ← image_preimage_inter,
      OrbitSurface.area_image Γ ((hm hs).inter hB.measurableSet) (hi.mono inter_subset_right)]
  rw [he, ← map_comap_subtype_coe hB.measurableSet, Measure.map_map
    (OrbitSurface.continuous_projection Γ).measurable measurable_subtype_coe,
    (chart_open_embedding Γ hB hi).measurableEmbedding.integral_map,
    (MeasurableEmbedding.subtype_coe hB.measurableSet).integral_map]
  rfl

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem green_chart_test {B : Set ℍ} (hB : IsOpen B) (hi : InjOn π₀ B)
    (v : OrbitSurface Γ → ℝ) (hc : HasCompactSupport v) (hs : tsupport v ⊆ π₀ '' B)
    (hv : ∀ z : ℍ, ContDiffAt ℝ 1 (realComplexLift Γ v) (z : ℂ)) :
    ∃ w : ℂ → ℝ, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ tsupport w ⊆ UpperHalfPlane.coe '' B ∧
      ∀ z ∈ B, w =ᶠ[𝓝 (z : ℂ)] realComplexLift Γ v := by
  classical
  let D := UpperHalfPlane.coe '' B
  let w := D.indicator (realComplexLift Γ v)
  let ι := π₀ ∘ (Subtype.val : B → ℍ)
  let K := ι ⁻¹' tsupport v
  have hK : IsCompact K := by
    apply (chart_open_embedding Γ hB hi).isEmbedding.isCompact_iff.mpr
    change IsCompact (ι '' ι ⁻¹' tsupport v)
    rw [image_preimage_eq_of_subset]
    · exact hc
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hs hx
      exact ⟨⟨y, hy⟩, rfl⟩
  let L := (UpperHalfPlane.coe ∘ (Subtype.val : B → ℍ)) '' K
  have hL : IsCompact L := hK.image (UpperHalfPlane.continuous_coe.comp continuous_subtype_val)
  have hLD : L ⊆ D := by
    rintro _ ⟨y, _, rfl⟩
    exact ⟨y.val, y.property, rfl⟩
  have hsub : tsupport w ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    have hxD : x ∈ D := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    obtain ⟨z, hz, rfl⟩ := hxD
    refine ⟨⟨z, hz⟩, subset_tsupport v ?_, rfl⟩
    intro he
    apply hx
    rw [show w (z : ℂ) = realComplexLift Γ v (z : ℂ) from
        indicator_of_mem (show (z : ℂ) ∈ D from ⟨z, hz, rfl⟩) _,
      realComplexLift_projection]
    exact he
  have he (z : ℍ) (hz : z ∈ B) : w =ᶠ[𝓝 (z : ℂ)] realComplexLift Γ v := by
    have hD : IsOpen D := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hB
    filter_upwards [hD.mem_nhds (show (z : ℂ) ∈ D from ⟨z,hz,rfl⟩)] with y hy
    exact indicator_of_mem hy _
  refine ⟨w, contDiff_iff_contDiffAt.mpr ?_, hL.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans hLD, he⟩
  intro x
  by_cases h : x ∈ D
  · obtain ⟨z,hz,rfl⟩ := h
    exact (hv z).congr_of_eventuallyEq (he z hz)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp fun hx => h (hLD (hsub hx)))

private theorem integral_upper_y_sq_cancel_real (F : ℂ → ℝ) (hF : Measurable F)
    (hZero : ∀ z : ℂ, z.im ≤ 0 → F z = 0) :
    (∫ z : ℍ, z.im ^ 2 * F (z : ℂ)) = ∫ z : ℂ, F z := by
  have h := WP.V5.Task2.CriticalMoving.ActualOperator.integral_upper_y_sq_cancel
    (fun z => (F z : ℂ)) (Complex.continuous_ofReal.measurable.comp hF)
    (fun z hz => by simp only [hZero z hz, Complex.ofReal_zero])
  have hc := congrArg Complex.re h
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re] using hc


omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem green_lift_constant {v : OrbitSurface Γ → ℝ} {z : ℍ} {c : ℝ}
    (h : v =ᶠ[𝓝 (π₀ z)] fun _ => c) :
    realComplexLift Γ v =ᶠ[𝓝 (z : ℂ)] fun _ => c := by
  have he := (OrbitSurface.continuous_projection Γ).continuousAt.tendsto (x := z) |>.eventually h
  filter_upwards [UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds he] with p hp
  obtain ⟨w,hw,rfl⟩ := hp
  exact (realComplexLift_projection Γ v w).trans hw

theorem green_pair_chart {B : Set ℍ} (hB : IsOpen B) (hi : InjOn π₀ B)
    (U : Set (OrbitSurface Γ)) (hBU : π₀ '' B ⊆ U) (o : OrbitSurface Γ)
    (u v : OrbitSurface Γ → ℝ)
    (hu : ∀ z : ℍ, π₀ z ∈ U \ {o} → DifferentiableAt ℝ (realComplexLift Γ u) (z : ℂ))
    (hv : ∀ z : ℍ, π₀ z ∈ U \ {o} → DifferentiableAt ℝ (realComplexLift Γ v) (z : ℂ))
    (hs : tsupport v ⊆ π₀ '' B) (hp : v =ᶠ[𝓝 o] fun _ => v o)
    (w : ℂ → ℝ) (hsw : tsupport w ⊆ UpperHalfPlane.coe '' B)
    (he : ∀ z ∈ B, w =ᶠ[𝓝 (z : ℂ)] realComplexLift Γ v) :
    (∫ q in U \ {o}, quotientGradientPair Γ (U \ {o}) u v hu hv q ∂OrbitSurface.area Γ) =
      ∫ z, euclideanPair (realComplexLift Γ u) w z := by
  let F := quotientGradientPair Γ (U \ {o}) u v hu hv
  let G := euclideanPair (realComplexLift Γ u) w
  have hF (q : OrbitSurface Γ) (hq : q ∉ U \ {o}) : F q = 0 := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
    unfold F quotientGradientPair
    rw [OrbitSurface.descend_projection, ite_eq_right hq]
  have hFA (q : OrbitSurface Γ) (hq : q ∉ π₀ '' B) : F q = 0 := by
    by_cases h : q ∈ U \ {o}
    · obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
      have hn : π₀ z ∉ tsupport v := fun h' => hq (hs h')
      have h0 := green_lift_constant Γ (v := v) (z := z) (c := 0)
        (notMem_tsupport_iff_eventuallyEq.mp hn)
      unfold F
      rw [quotientGradientPair_projection Γ _ _ _ _ _ z h]
      simp [h0.fderiv_eq]
    · exact hF q h
  have hG (z : ℂ) (hz : z ∉ UpperHalfPlane.coe '' B) : G z = 0 := by
    have hn : z ∉ tsupport w := fun h' => hz (hsw h')
    simp [G, euclideanPair, (notMem_tsupport_iff_eventuallyEq.mp hn).fderiv_eq]
  have hm : Measurable G := by
    have hD (f : ℂ → ℝ) (e : ℂ) : Measurable (fun z => fderiv ℝ f z e) :=
      (ContinuousLinearMap.apply ℝ ℝ e).continuous.measurable.comp (measurable_fderiv ℝ f)
    exact ((hD _ _).mul (hD _ _)).add ((hD _ _).mul (hD _ _))
  have h0 (z : ℂ) (hz : z.im ≤ 0) : G z = 0 := by
    apply hG
    rintro ⟨x,_,rfl⟩
    exact hz.not_gt x.im_pos
  have hout (z : ℍ) (hz : z ∉ B) : z.im ^ 2 * G (z : ℂ) = 0 := by
    rw [hG, mul_zero]
    rintro ⟨y,hy,h⟩
    exact hz (UpperHalfPlane.isOpenEmbedding_coe.injective h ▸ hy)
  change (∫ q in U \ {o}, F q ∂OrbitSurface.area Γ) = ∫ z, G z
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hFA, green_chart_integral Γ hB hi,
    ← integral_upper_y_sq_cancel_real G hm h0,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  apply setIntegral_congr_fun hB.measurableSet
  intro z hz
  by_cases ho : π₀ z = o
  · have ha : π₀ z ∉ U \ {o} := fun h => h.2 ho
    have hp' : v =ᶠ[𝓝 (π₀ z)] fun _ => v o := by rwa [ho]
    simp [hF _ ha, G, euclideanPair, (he z hz).fderiv_eq, (green_lift_constant Γ hp').fderiv_eq]
  · have ha : π₀ z ∈ U \ {o} := ⟨hBU ⟨z,hz,rfl⟩, ho⟩
    unfold F
    dsimp only
    rw [quotientGradientPair_projection Γ _ _ _ _ _ z ha]
    simp only [G, euclideanPair, (he z hz).fderiv_eq]
end WP.V5.Local.ConformalWitness.AnchoredHull
