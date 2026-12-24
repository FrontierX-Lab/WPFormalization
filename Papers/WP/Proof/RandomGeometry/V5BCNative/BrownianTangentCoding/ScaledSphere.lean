import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteDilation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.NaturalVolume
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredTangentCodeDistances
import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

/-! Identify the actual excursion of rescaled duration with the scaled
unit code, preserving the original root and the exact volume scaling. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Brownian.TangentCoding

open Set MeasureTheory WP.V5.MeasuredGeometry
open scoped ENNReal NNReal

/-- The same measured isometry matches every point of the original
unit contour to the dilated time. In particular it preserves any
chosen contour root and the full ambient natural measure. -/
theorem dilated_finite_code_measured_isometry_at_all_times
    (Λ : ℝ≥0) (hΛ : 0<(Λ:ℝ)) (e z : ℝ → ℝ) (he : Continuous e) (hz : Continuous z) :
    let T := (Λ:ℝ)^4
    let hT : 0<T := pow_pos hΛ 4
    let X := scaleProper Λ hΛ (Λ^4) (finiteCodePointedMeasured 1 zero_le_one e z hz).toProper
    let eT := dilatedPath T ((Λ:ℝ)^2) e
    let zT := dilatedPath T Λ z
    let Y := finiteCodePointedMeasured T hT.le eT zT (continuous_dilatedPath T Λ z hz)
    ∃ ψ : X ≃ᵢ Y,
      (∀ s : Icc (0:ℝ) 1, ψ (finiteCodeProjection 1 e z s) =
        finiteCodeProjection T eT zT (scaleFiniteTime T hT s)) ∧
      X.measure.map ψ = Y.measure := by
  intro T hT L eT zT Y
  let p (s : Icc (0:ℝ) 1) : L := finiteCodeProjection 1 e z s
  let q (s : Icc (0:ℝ) 1) : Y := finiteCodeProjection T eT zT (scaleFiniteTime T hT s)
  have hSurjP : Function.Surjective p := finiteCodeProjection_surjective 1 e z
  have hSurjQ : Function.Surjective q :=
    (finiteCodeProjection_surjective T eT zT).comp (scaleFiniteTime T hT).surjective
  have hD (s t : Icc (0:ℝ) 1) : dist (q s) (q t) = dist (p s) (p t) :=
    finiteCodeProjection_dist_dilation T Λ ((Λ:ℝ)^2) hT hΛ (pow_pos hΛ 2) e z he hz s t
  let k (x : L) : Icc (0:ℝ) 1 := Classical.choose (hSurjP x)
  have hk (x : L) : p (k x) = x := Classical.choose_spec (hSurjP x)
  let f (x : L) : Y := q (k x)
  have hfCode (s : Icc (0:ℝ) 1) : f (p s) = q s := by
    apply eq_of_dist_eq_zero
    change dist (q (k (p s))) (q s) = 0
    rw [hD,hk,dist_self]
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (q (k x)) (q (k y)) = dist x y
    rw [hD,hk,hk]
  have hfs : Function.Surjective f := by
    intro y
    obtain ⟨s,rfl⟩ := hSurjQ y
    exact ⟨p s,hfCode s⟩
  let ψ : L ≃ᵢ Y := ⟨Equiv.ofBijective f ⟨hf.injective,hfs⟩,hf⟩
  refine ⟨ψ,hfCode,?_⟩
  let pR (t : ℝ) : L := realFiniteCodeProjection 1 zero_le_one e z t
  let qR (t : ℝ) : Y := realFiniteCodeProjection T hT.le eT zT t
  have hpR : Measurable pR := (continuous_realFiniteCodeProjection 1 zero_le_one e z hz).measurable
  have hScale := coded_duration_measure pR hpR T hT
  have hMass : ENNReal.ofReal T = ((Λ^4 : ℝ≥0):ℝ≥0∞) := by
    rw [show T = ((Λ^4:ℝ≥0):ℝ) by simp only [T,NNReal.coe_pow],ENNReal.ofReal_coe_nnreal]
  change Measure.map f (((Λ^4 : ℝ≥0):ℝ≥0∞) •
    ((volume : Measure ℝ).restrict (Icc 0 1)).map pR) =
    ((volume : Measure ℝ).restrict (Icc 0 T)).map qR
  have hDilated : Measurable (fun t : ℝ => pR (t/T)) := hpR.comp (measurable_id.div_const T)
  rw [← hMass,← hScale,Measure.map_map hf.continuous.measurable hDilated]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t ht
  have h₀ : t/T ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hT.le,(div_le_iff₀ hT).mpr (ht.2.trans_eq (one_mul _).symm)⟩
  let s : Icc (0:ℝ) 1 := ⟨t/T,h₀⟩
  have heq : scaleFiniteTime T hT s = ⟨t,ht⟩ :=
    Subtype.ext (div_mul_cancel₀ t hT.ne')
  change f (finiteCodeProjection 1 e z (clampedFiniteTime 1 zero_le_one (t/T))) =
    finiteCodeProjection T eT zT (clampedFiniteTime T hT.le t)
  rw [show clampedFiniteTime 1 zero_le_one (t/T) = s from clampedFiniteTime_mem _ _ s,hfCode]
  change finiteCodeProjection T eT zT (scaleFiniteTime T hT s) = _
  rw [heq,show clampedFiniteTime T hT.le t = (⟨t,ht⟩ : Icc 0 T) from clampedFiniteTime_mem T hT.le ⟨t,ht⟩]

/-- The duration-`Λ⁴` excursion obtained by dilating the very same unit code
is the rooted metric–measure space with distances scaled by `Λ` and volume
scaled by `Λ⁴`. The identification is made on the original code times. -/
theorem dilated_finite_code_rooted_measured_isometry
    (Λ : ℝ≥0) (hΛ : 0<(Λ:ℝ)) (e z : ℝ → ℝ) (he : Continuous e) (hz : Continuous z) :
    let T := (Λ:ℝ)^4
    let hT : 0<T := pow_pos hΛ 4
    RootedMeasuredIsometry
      (scaleProper Λ hΛ (Λ^4) (finiteCodePointedMeasured 1 zero_le_one e z hz).toProper).toPointedMeasured
      (finiteCodePointedMeasured T hT.le (dilatedPath T ((Λ:ℝ)^2) e) (dilatedPath T Λ z)
        (continuous_dilatedPath T Λ z hz)).toPointedMeasured := by
  intro T hT
  obtain ⟨ψ,hCode,hMass⟩ := dilated_finite_code_measured_isometry_at_all_times Λ hΛ e z he hz
  refine ⟨ψ,?_,hMass⟩
  let s : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let eT := dilatedPath T ((Λ:ℝ)^2) e
  let zT := dilatedPath T Λ z
  change ψ (realFiniteCodeProjection 1 zero_le_one e z 0) =
    realFiniteCodeProjection T hT.le eT zT 0
  have h₀ : clampedFiniteTime 1 zero_le_one 0 = s := clampedFiniteTime_mem 1 zero_le_one s
  have h₁ : scaleFiniteTime T hT s = clampedFiniteTime T hT.le 0 := by
    apply Subtype.ext
    change 0*T = max 0 (min 0 T)
    rw [zero_mul,min_eq_left hT.le,max_self]
  change ψ (finiteCodeProjection 1 e z (clampedFiniteTime 1 zero_le_one 0)) =
    finiteCodeProjection T eT zT (clampedFiniteTime T hT.le 0)
  rw [h₀,hCode s,h₁]

end WP.V5.Brownian.TangentCoding
