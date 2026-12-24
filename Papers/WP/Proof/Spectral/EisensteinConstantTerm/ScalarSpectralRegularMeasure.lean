import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralRegularStoneWindow
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Identification of the actual measure on the open regular spectrum
from the tested Stone identity and Radon uniqueness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ComplexConjugate Topology

attribute [local instance] Measure.Subtype.measureSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

private theorem exists_compact_extension_of_open_subtype
    (U : Set ℝ) (hU : IsOpen U) (f : C_c(U,ℝ)) :
    ∃ φ : ℝ→ℝ, UniformContinuous φ ∧ HasCompactSupport φ ∧ tsupport φ⊆U ∧
      (∀ x : U, φ x=f x) ∧ (∀ x ∉ U, φ x=0) := by
  classical
  let φ (x : ℝ) := if hx : x∈U then f ⟨x,hx⟩ else 0
  have hRestrict (x : U) : φ x=f x := dite_eq_left x.property
  have hZero (x : ℝ) (hx : x∉U) : φ x=0 := dite_eq_right hx
  let K := ((↑) : U→ℝ) '' tsupport f
  have hK : IsCompact K := f.hasCompactSupport.image continuous_subtype_val
  have hKU : K⊆U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hZ (x : ℝ) (hx : x∉K) : φ x=0 := by
    by_cases h : x∈U
    · rw [hRestrict ⟨x,h⟩]
      exact image_eq_zero_of_notMem_tsupport (fun ht => hx ⟨⟨x,h⟩,ht,rfl⟩)
    · exact hZero x h
  have hφK : tsupport φ⊆K := closure_minimal (fun x hx => by
    by_contra hn
    exact hx (hZ x hn)) hK.isClosed
  have hContOn : ContinuousOn φ U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun x => (hRestrict x).symm
  have hCont : Continuous φ := continuous_iff_continuousAt.mpr fun x => by
    by_cases hx : x∈U
    · exact (hContOn x hx).continuousAt (hU.mem_nhds hx)
    · have hxK : x∉K := fun h => hx (hKU h)
      have hC : ContinuousAt (fun _ : ℝ => (0:ℝ)) x := continuousAt_const
      refine hC.congr (Eventually.mono ?_ fun y hy => (hZ y hy).symm)
      exact hK.isClosed.isOpen_compl.mem_nhds hxK
  have hCompact : HasCompactSupport φ := hK.of_isClosed_subset isClosed_closure hφK
  exact ⟨φ,hCompact.uniformContinuous_of_continuous hCont,hCompact,hφK.trans hKU,hRestrict,hZero⟩

/-- The regular open part of the spectral measure is exactly the positive
density read from the two genuine boundary branches. -/
theorem scalar_spectral_measure_regular_density
    (ν : Measure ℝ) [IsFiniteMeasure ν] (F : ℂ→ℂ)
    (hRep : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
      F s=∫ t : ℝ, ((t:ℂ)-s*(1-s))⁻¹ ∂ν)
    (U : Set ℝ) (hU : IsOpen U)
    (hSupport : ∀ x∈U, 1/4<x ∧
      ContinuousAt F (rightLowerBoundaryParameter x 0) ∧
      ContinuousAt F (conj (rightLowerBoundaryParameter x 0)))
    (d : ℝ→ℝ)
    (hD : ∀ x∈U, d x=
      (F (conj (rightLowerBoundaryParameter x 0))-F (rightLowerBoundaryParameter x 0)).im/(2*Real.pi))
    (hPos : ∀ x∈U, 0≤d x) :
    Measure.comap ((↑) : U→ℝ) ν =
      (volume : Measure U).withDensity (fun x => ENNReal.ofReal (d x)) := by
  let A := Measure.comap ((↑) : U→ℝ) ν
  have hA : IsFiniteMeasure A := ⟨by
    rw [comap_subtype_coe_apply hU.measurableSet]
    exact measure_lt_top _ _⟩
  let _ : IsFiniteMeasure A := hA
  have hOpen : IsOpenEmbedding ((↑) : U→ℝ) := hU.isOpenEmbedding_subtypeVal
  let _ : LocallyCompactSpace U := hOpen.locallyCompactSpace
  let _ : IsFiniteMeasureOnCompacts (volume : Measure U) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtype_val
      (MeasurableEmbedding.subtype_coe hU.measurableSet)
  let dens (x : U) := d x
  have hdU : Continuous dens := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let b (p : U) := rightLowerBoundaryParameter p.val 0
    have hp : Continuous (fun y : U => (y.val,(0:ℝ))) :=
      continuous_subtype_val.prodMk continuous_const
    have hb : Continuous b := right_lower_boundary_parameter_continuous.comp hp
    have hc : Continuous (fun p => conj (b p)) := Complex.continuous_conj.comp hb
    have ha : ContinuousAt F (b x) := (hSupport x x.property).2.1
    have hB : ContinuousAt F (conj (b x)) := (hSupport x x.property).2.2
    have hJump : ContinuousAt (fun p => F (conj (b p))-F (b p)) x :=
      (hB.comp_of_eq (x:=x) hc.continuousAt rfl).sub (ha.comp_of_eq (x:=x) hb.continuousAt rfl)
    exact (((Complex.continuous_im.continuousAt).comp' hJump).div_const _).congr
      (Eventually.of_forall fun p => (hD p p.property).symm)
  let B := (volume : Measure U).withDensity (fun x => ENNReal.ofReal (dens x))
  let _ : IsLocallyFiniteMeasure B := IsLocallyFiniteMeasure.withDensity_ofReal hdU
  change A=B
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨φ,hφ,hφK,hφU,hExt,hZ⟩ := exists_compact_extension_of_open_subtype U hU f
  have hν : (∫ x : U, f x ∂A) = ∫ x, φ x ∂ν := by
    have hRestrict := integral_subtype_comap (μ:=ν) hU.measurableSet φ
    change (∫ x : U, φ x ∂A) = _ at hRestrict
    simpa only [hExt,←integral_indicator hU.measurableSet,
      show U.indicator φ=φ from by
        ext x
        by_cases hx : x∈U <;> simp [hx,hZ]] using hRestrict
  rw [hν,show B=(volume : Measure U).withDensity (fun x => ENNReal.ofReal (dens x)) from rfl,
    integral_withDensity_eq_integral_toReal_smul (hdU.measurable.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  have hdR (x : U) : (ENNReal.ofReal (dens x)).toReal=d x :=
    ENNReal.toReal_ofReal (hPos x x.property)
  simp only [hdR,smul_eq_mul]
  rw [scalar_spectral_measure_regular_stone_window ν F hRep φ hφ hφK
    (fun x hx => hSupport x (hφU hx))]
  have hMain := integral_subtype hU.measurableSet (fun x => d x*φ x)
  change (∫ x : U, d x*φ x) = _ at hMain
  rw [←integral_indicator hU.measurableSet] at hMain
  rw [show (∫ x : U, d x*f x) = ∫ x : U, d x*φ x by simp only [hExt],hMain]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x∈U
    · simp [hx,hD x hx,mul_comm]
    · simp [hx,hZ x hx]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
