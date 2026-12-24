import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralEnergyMeasure
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralAtoms
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness
import Papers.WP.Proof.Spectral.Classical.UnboundedResolventReduction

/-! On the original unbounded energy variable the full scalar spectral
measure has the actual point projections and no lost mass at the shift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set MeasureTheory Filter
open scoped CStarAlgebra InnerProductSpace Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem real_shift_eigenvector_iff
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V)
    (hRight : ∀ y : V, ∃ hy : R y∈A.domain, A ⟨R y,hy⟩+R y=y)
    (hLeft : ∀ v : A.domain, R (A v+(v:V))=(v:V))
    {x : ℝ} (hx : 0≤x) (v : V) :
    R v=(((x+1)⁻¹:ℝ):ℂ) • v ↔ v∈eigenspace A x := by
  have hNZ : x+1≠0 := by linarith
  have hOne : ((x:ℂ)+1)*(((x+1)⁻¹:ℝ):ℂ)=1 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_mul,mul_inv_cancel₀ hNZ,
      Complex.ofReal_one]
  rw [mem_eigenspace_iff]
  constructor
  · intro hR
    let w := ((x:ℂ)+1) • v
    have hw : R w=v := by rw [show w=((x:ℂ)+1) • v from rfl,map_smul,hR,smul_smul,hOne,one_smul]
    obtain ⟨hD,hA⟩ := hRight w
    have hv : v∈A.domain := hw ▸ hD
    refine ⟨hv,?_⟩
    have he : (⟨R w,hD⟩ : A.domain)=⟨v,hv⟩ := Subtype.ext hw
    rw [he,hw,show w=((x:ℂ)+1) • v from rfl,add_smul,one_smul] at hA
    exact add_right_cancel hA
  · rintro ⟨hD,hA⟩
    have h := hLeft ⟨v,hD⟩
    change A ⟨v,hD⟩=(x:ℂ) • v at hA
    have he : A ⟨v,hD⟩+v=((x:ℂ)+1) • v := by rw [hA,add_smul,one_smul]
    rw [he,map_smul] at h
    calc
      R v = (1:ℂ) • R v := (one_smul _ _).symm
      _ = (((x+1)⁻¹:ℝ):ℂ) • (((x:ℂ)+1) • R v) := by rw [smul_smul,mul_comm _ ((x:ℂ)+1),hOne]
      _ = (((x+1)⁻¹:ℝ):ℂ) • v := by rw [h]

/-- The same original diagonal Stieltjes measure has norm-square total mass
and the exact atoms of the original partial operator, including any
embedded point below or above the continuous threshold. -/
theorem exists_diagonal_energy_spectral_measure_with_atoms
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hRight : ∀ y : V, ∃ hy : R y∈A.domain, A ⟨R y,hy⟩+R y=y)
    (hLeft : ∀ v : A.domain, R (A v+(v:V))=(v:V))
    (hSpectrum : spectrum ℝ R ⊆ Icc 0 1)
    (u : V) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν.real univ=‖u‖^2 ∧ ν (Iio 0)=0 ∧
      ν (realSpectrum A)ᶜ=0 ∧
      (∀ z : ℂ, z.im≠0 → IsResolventAt A z →
        ⟪u,partialResolvent A z u⟫_ℂ=∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂ν) ∧
      ∀ x : ℝ, 0≤x → ∃ v∈eigenspace A x,
        (∀ w∈eigenspace A x, ⟪w,u-v⟫_ℂ=0) ∧ ν.real {x}=‖v‖^2 := by
  obtain ⟨η,hη,hMass,hCFC⟩ := exists_scalar_spectral_measure R hR u
  let _ : IsFiniteMeasure η := hη
  let S := spectrum ℝ R
  let ν := measureInRealSpectralEnergy η
  let P : Set S := {t | t.val≠0}
  have hP : η.restrict P=η := by
    obtain ⟨w,hw,_hPerp,hwM⟩ := scalar_spectral_measure_atom R hR u η hCFC 0
    have hRw : R w=0 := by simpa using hw
    obtain ⟨hD,hA⟩ := hRight w
    have he : (⟨R w,hD⟩ : A.domain)=0 := Subtype.ext hRw
    have hZero : A ⟨R w,hD⟩=0 := by
      change A.toFun (⟨R w,hD⟩ : A.domain)=0
      rw [he,map_zero]
    rw [hZero,hRw,add_zero] at hA
    have hwZ : w=0 := hA.symm
    have hzero : η.real {t : S | t.val=0}=0 := by simpa only [hwZ,norm_zero,zero_pow (by decide : 2≠0)] using hwM
    have hnull : η {t : S | t.val=0}=0 := by
      have h := congrArg ENNReal.ofReal hzero
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero] using h
    apply Measure.restrict_eq_self_of_ae_mem
    have hS : {t : S | t∉P}={t : S | t.val=0} := by ext t; exact not_not
    rw [ae_iff,hS]
    exact hnull
  have hMap : ν=Measure.map realSpectralEnergy η := by
    change Measure.map realSpectralEnergy (η.restrict P)=_
    rw [hP]
  have hν : IsFiniteMeasure ν := inferInstance
  refine ⟨ν,hν,?_,?_,?_,?_ ,?_⟩
  · rw [measureReal_def,hMap,Measure.map_apply (measurable_real_spectral_energy R) MeasurableSet.univ,
      preimage_univ]
    exact hMass
  · change Measure.map realSpectralEnergy (η.restrict P) (Iio 0)=0
    rw [Measure.map_apply (measurable_real_spectral_energy R) measurableSet_Iio,
      Measure.restrict_apply ((measurable_real_spectral_energy R) measurableSet_Iio),
      show realSpectralEnergy ⁻¹' Iio (0:ℝ) ∩ P=∅ from ?_,measure_empty]
    rw [eq_empty_iff_forall_notMem]
    rintro t ⟨ht,hPt⟩
    have he : 0<t.val := lt_of_le_of_ne (hSpectrum t.property).1 (Ne.symm hPt)
    have hE := (one_le_inv₀ he).mpr (hSpectrum t.property).2
    change t.val⁻¹-1<0 at ht
    linarith
  · let B : Set ℝ := {x | 0≤x ∧ (x+1)⁻¹∈spectrum ℝ R}
    have hB : MeasurableSet B := measurableSet_Ici.inter
      ((spectrum.isCompact R).isClosed.measurableSet.preimage
        ((measurable_id.add measurable_const).inv))
    have hBSpec : B⊆realSpectrum A := by
      rintro x ⟨hx,hxS⟩
      let z : ℂ := (((x+1)⁻¹:ℝ):ℂ)
      have hz : z≠0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (by linarith))
      have hzSpec : z∈spectrum ℂ R := by
        rw [←hR.spectrumRestricts.algebraMap_image]
        exact ⟨(x+1)⁻¹,hxS,rfl⟩
      have hzEq : (-1:ℂ)+z⁻¹=(x:ℂ) := by
        dsimp [z]
        rw [←Complex.ofReal_inv,inv_inv,Complex.ofReal_add,Complex.ofReal_one]
        ring
      intro hxRes
      have hxR : IsResolventAt A ((-1:ℂ)+z⁻¹) := by rw [hzEq]; exact hxRes
      exact (bounded_resolvent_inverse_notMem_spectrum A (-1) z hz R
        (fun y => by simpa only [neg_one_smul,sub_neg_eq_add] using hRight y)
        (fun y => by simpa only [neg_one_smul,sub_neg_eq_add] using hLeft y) hxR) hzSpec
    have hB0 : ν Bᶜ=0 := by
      change Measure.map realSpectralEnergy (η.restrict P) Bᶜ=0
      rw [Measure.map_apply (measurable_real_spectral_energy R) hB.compl,
        Measure.restrict_apply ((measurable_real_spectral_energy R) hB.compl)]
      have hEmpty : realSpectralEnergy ⁻¹' Bᶜ ∩ P=∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro t ⟨ht,hPt⟩
        have hp : 0<t.val := lt_of_le_of_ne (hSpectrum t.property).1 (Ne.symm hPt)
        have hE := (one_le_inv₀ hp).mpr (hSpectrum t.property).2
        apply ht
        change 0≤t.val⁻¹-1 ∧ (t.val⁻¹-1+1)⁻¹∈spectrum ℝ R
        rw [sub_add_cancel,inv_inv]
        exact ⟨sub_nonneg.mpr hE,t.property⟩
      rw [hEmpty,measure_empty]
    exact le_antisymm ((measure_mono (compl_subset_compl.mpr hBSpec)).trans_eq hB0) bot_le
  · intro z hz hA
    exact diagonal_energy_spectral_measure_of_original_shift A R hR hRight u η hCFC z hz hA
  · intro x hx
    let a := (x+1)⁻¹
    have hx1 : 0<x+1 := by linarith
    have ha : 0<a := inv_pos.mpr hx1
    obtain ⟨v,hEig,hPerp,hAt⟩ := scalar_spectral_measure_atom R hR u η hCFC a
    refine ⟨v,(real_shift_eigenvector_iff A R hRight hLeft hx v).mp hEig,
      fun w hw => hPerp w ((real_shift_eigenvector_iff A R hRight hLeft hx w).mpr hw),?_⟩
    change (Measure.map realSpectralEnergy (η.restrict P) {x}).toReal=‖v‖^2
    rw [Measure.map_apply (measurable_real_spectral_energy R) (measurableSet_singleton x),
      Measure.restrict_apply ((measurable_real_spectral_energy R) (measurableSet_singleton x))]
    have hSet : realSpectralEnergy ⁻¹' {x} ∩ P={t : S | t.val=a} := by
      ext t
      change (t.val⁻¹-1=x ∧ t.val≠0) ↔ t.val=a
      constructor
      · rintro ⟨h,_⟩
        have he : t.val⁻¹=x+1 := by linarith
        change t.val=(x+1)⁻¹
        rw [←he,inv_inv]
      · intro h
        rw [h]
        exact ⟨by simp [a],ha.ne'⟩
    rw [hSet]
    exact hAt

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
