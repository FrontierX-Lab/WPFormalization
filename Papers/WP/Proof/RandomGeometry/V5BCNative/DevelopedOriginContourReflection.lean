import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOppositeContourLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginNearestLeafReadout

/-! Reflect the original right-first clock in the same finite joint law
to obtain the ordinary index order of the GHP consumer. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open MeasureTheory Set Filter ProbabilityTheory
open scoped UpperHalfPlane unitInterval Topology ENNReal ProbabilityTheory

namespace WP.V5.Brownian.BC
open WP.V5.Brownian WP.V5.Brownian.Classical WP.V5.Brownian.Classical.ConditionalTransport
open WP.V5.Local WP.V5.Local.Representation

/-- Reflection changes both the exact raw time and every leaf stamp.
The same downstairs sample and the same least-index tie are retained. -/
theorem fullAreaLeafTimeKernel_reflect {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Ω → CofiniteSurfaceGroup) (hΓ : Measurable Γ) {n : ℕ}
    (times : Ω → Fin (n+1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (time : Ω × ℍ → I) (hTime : Measurable time) :
    fullAreaLeafTimeKernel Γ hΓ
      (fun ω i => unitInterval.symm (times ω i)) (unitInterval.symm ∘ time) =
      (fullAreaLeafTimeKernel Γ hΓ times time).map
        (fun p : I × ℍ => (unitInterval.symm p.1,p.2)) := by
  let R (p : I × ℍ) := (unitInterval.symm p.1,p.2)
  have hR : Measurable R := (unitInterval.measurable_symm.comp measurable_fst).prodMk measurable_snd
  have ht (i : Fin (n+1)) : Measurable (fun ω => unitInterval.symm (times ω i)) :=
    unitInterval.measurable_symm.comp (hTimes i)
  have hs : Measurable (unitInterval.symm ∘ time) := unitInterval.measurable_symm.comp hTime
  ext ω A hA
  rw [Kernel.map_apply _ hR,fullAreaLeafTimeKernel_apply Γ hΓ
    (fun ω i => unitInterval.symm (times ω i)) ht (unitInterval.symm ∘ time) hs ω,
    fullAreaLeafTimeKernel_apply Γ hΓ times hTimes time hTime ω]
  have hChoice : Measurable (fun z : ℍ => (nearestLeafTime (times ω) (time (ω,z)),z)) :=
    (measurable_nearestLeafTime (fun _ : ℍ => times ω) (fun z => time (ω,z))
      (fun _ => measurable_const) (hTime.comp (measurable_const.prodMk measurable_id))).prodMk measurable_id
  rw [Measure.map_map hR hChoice]
  have he : (fun z : ℍ => (nearestLeafTime (fun i => unitInterval.symm (times ω i))
      ((unitInterval.symm ∘ time) (ω,z)),z)) =
      R ∘ (fun z : ℍ => (nearestLeafTime (times ω) (time (ω,z)),z)) := by
    funext z
    simp only [Function.comp_apply,nearestLeafTime,nearestLeafIndex_opposite_clock,R]
  rw [he]

/-- Reflection preserves the uniform conditional limit and uses the
actual Lebesgue reflection, including both endpoints. -/
theorem weakInProbabilityToUniform_interval_reflect {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (q : ∀ n, Kernel (Ω n) I) [∀ n, IsMarkovKernel (q n)]
    (h : WeakInProbabilityToUniform P q) :
    let _ : ∀ n, IsMarkovKernel ((q n).map unitInterval.symm) :=
      fun n => Kernel.IsMarkovKernel.map (q n) unitInterval.measurable_symm
    WeakInProbabilityToUniform P (fun n => (q n).map unitInterval.symm) := by
  intro hMark
  let r (x : ℝ) := 1-x
  let R (ν : ProbabilityMeasure ℝ) := ν.map r
  have hr : Continuous r := continuous_const.sub continuous_id
  have hR : Continuous R := ProbabilityMeasure.continuous_map hr
  have hComp : ((↑) : I → ℝ) ∘ unitInterval.symm = r ∘ ((↑) : I → ℝ) := rfl
  have hVol : (volume : Measure I).map ((↑) : I → ℝ) = uniformUnitInterval.toMeasure :=
    unitInterval.measurePreserving_coe.map_eq
  have hR0 : R uniformUnitInterval = uniformUnitInterval := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,←hVol,
      Measure.map_map hr.measurable measurable_subtype_coe,←hComp,
      ←Measure.map_map measurable_subtype_coe unitInterval.measurable_symm,
      unitInterval.measurePreserving_symm.map_eq]
  have hLaw (n : ℕ) (ω : Ω n) : realLaw ((q n).map unitInterval.symm) ω = R (realLaw (q n) ω) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [realLaw,R,ProbabilityMeasure.toMeasure_map]
    change Measure.map ((↑) : I → ℝ) (((q n).map unitInterval.symm) ω) =
      Measure.map r (Measure.map ((↑) : I → ℝ) (q n ω))
    rw [Kernel.map_apply _ unitInterval.measurable_symm,
      Measure.map_map measurable_subtype_coe unitInterval.measurable_symm,
      hComp,←Measure.map_map hr.measurable measurable_subtype_coe]
  intro U hU
  have hPre : R ⁻¹' U ∈ 𝓝 uniformUnitInterval := hR.continuousAt (hR0.symm ▸ hU)
  simpa only [Set.mem_preimage,←hLaw] using h (R ⁻¹' U) hPre

/-- Reflecting the time coordinate on a full-area kernel and then
taking its time marginal gives the reflection of the marginal. -/
theorem leaf_kernel_reflection_fst {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Kernel Ω (I × ℍ)) :
    (ρ.map (fun p : I × ℍ => (unitInterval.symm p.1,p.2))).fst =
      ρ.fst.map unitInterval.symm := by
  let r (p : I × ℍ) := (unitInterval.symm p.1,p.2)
  have hr : Measurable r := (unitInterval.measurable_symm.comp measurable_fst).prodMk measurable_snd
  ext ω A hA
  rw [Kernel.fst_apply,Kernel.map_apply _ hr,Kernel.map_apply _ unitInterval.measurable_symm,
    Kernel.fst_apply,Measure.map_map measurable_fst hr,
    Measure.map_map unitInterval.measurable_symm measurable_fst]
  rfl

/-- The same conditional full-area sample is retained after
reflection on the time coordinate of a joint measure. -/
theorem leaf_kernel_joint_reflection_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (ρ : Kernel Ω (I × ℍ)) [IsMarkovKernel ρ] :
    let r (p : I × ℍ) := (unitInterval.symm p.1,p.2)
    let R (w : Ω × (I × ℍ)) := (w.1,r w.2)
    let _ := Kernel.IsMarkovKernel.map ρ ((unitInterval.measurable_symm.comp measurable_fst).prodMk measurable_snd)
    P ⊗ₘ ρ.map r = (P ⊗ₘ ρ).map R := by
  intro r R hMark
  have hr : Measurable r := (unitInterval.measurable_symm.comp measurable_fst).prodMk measurable_snd
  have hR : Measurable R := measurable_fst.prodMk (hr.comp measurable_snd)
  ext A hA
  rw [Measure.compProd_apply hA,Measure.map_apply hR hA,Measure.compProd_apply (hR hA)]
  apply lintegral_congr
  intro ω
  have hProd : Measurable (Prod.mk ω : I × ℍ → Ω × (I × ℍ)) :=
    measurable_const.prodMk measurable_id
  rw [Kernel.map_apply' ρ hr ω (hProd hA)]
  rfl

end WP.V5.Brownian.BC
