import Papers.WP.Proof.Local.ConformalWitness.DenseEndpoint.AreaBiasIdentity
import Papers.WP.Proof.Local.ConformalWitness.DenseEndpoint.LawMixtures

/-! The area bias and uniform roots of N.2 constructed from one new-area
volume kernel. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology

namespace WP.V5.Local.ConformalWitness.DenseEndpoint

section VolumeKernel

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Root distribution under the normalized new volume of each surface. -/
def uniformNewRootLaw (newVolume : Ω → Measure X)
    (hArea : ∀ s, newVolume s univ ≠ 0 ∧ newVolume s univ ≠ ⊤)
    (s : Ω) : ProbabilityMeasure X :=
  ⟨(newVolume s univ)⁻¹ • newVolume s, ⟨by
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (hArea s).1 (hArea s).2]⟩⟩

theorem aemeasurable_uniformNewRootLaw {newVolume : Ω → Measure X} {wp : Measure Ω}
    (hVolume : AEMeasurable newVolume wp)
    (hArea : ∀ s, newVolume s univ ≠ 0 ∧ newVolume s univ ≠ ⊤) :
    AEMeasurable (uniformNewRootLaw newVolume hArea) wp := by
  have hNormalize : Measurable (fun vol : Measure X => (vol univ)⁻¹ • vol) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (Measure.measurable_coe MeasurableSet.univ).inv.mul (Measure.measurable_coe hA)
  exact (hNormalize.comp_aemeasurable hVolume).subtype_mk

theorem measurable_uniformNewRootLaw (newVolume : Kernel Ω X)
    (hArea : ∀ s, newVolume s univ ≠ 0 ∧ newVolume s univ ≠ ⊤) :
    Measurable (uniformNewRootLaw newVolume hArea) := by
  have hMeasure : Measurable (fun s => (newVolume s univ)⁻¹ • newVolume s) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.smul_apply, smul_eq_mul]
    exact (newVolume.measurable_coe MeasurableSet.univ).inv.mul
      (newVolume.measurable_coe hA)
  exact hMeasure.subtype_mk

/-- Surface law with density equal to its new area divided by the
expected new area. -/
def newAreaBiasedSurfaceLaw (wp : ProbabilityMeasure Ω) (newVolume : Ω → Measure X)
    (hMeanPos : (∫⁻ s, newVolume s univ ∂(wp : Measure Ω)) ≠ 0)
    (hMeanFinite : (∫⁻ s, newVolume s univ ∂(wp : Measure Ω)) ≠ ⊤) :
    ProbabilityMeasure Ω :=
  ⟨(∫⁻ s, newVolume s univ ∂(wp : Measure Ω))⁻¹ •
    (wp : Measure Ω).withDensity (fun s => newVolume s univ), ⟨by
      rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        smul_eq_mul, ENNReal.inv_mul_cancel hMeanPos hMeanFinite]⟩⟩

theorem newAreaBiasedSurfaceLaw_absolutelyContinuous
    (wp : ProbabilityMeasure Ω) (newVolume : Ω → Measure X)
    (hMeanPos : (∫⁻ s, newVolume s univ ∂(wp : Measure Ω)) ≠ 0)
    (hMeanFinite : (∫⁻ s, newVolume s univ ∂(wp : Measure Ω)) ≠ ⊤) :
    (newAreaBiasedSurfaceLaw wp newVolume hMeanPos hMeanFinite : Measure Ω) ≪ (wp : Measure Ω) :=
  (withDensity_absolutelyContinuous _ _).smul_left _

variable [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X]
  [OpensMeasurableSpace (ProbabilityMeasure X)]

/-- The distribution of the actual uniform new-root laws under the
new-area bias gives exactly the normalized annealed new volume. -/
theorem new_area_biased_root_barycenter (wp : ProbabilityMeasure Ω) (newVolume : Kernel Ω X)
    (hArea : ∀ s, newVolume s univ ≠ 0 ∧ newVolume s univ ≠ ⊤)
    (hMeanPos : (∫⁻ s, newVolume s univ ∂(wp : Measure Ω)) ≠ 0)
    (hMeanFinite : (∫⁻ s, newVolume s univ ∂(wp : Measure Ω)) ≠ ⊤) :
    (probabilityLawBarycenter ((newAreaBiasedSurfaceLaw wp newVolume hMeanPos hMeanFinite).map
      (uniformNewRootLaw newVolume hArea)) : Measure X) =
      (∫⁻ s, newVolume s univ ∂(wp : Measure Ω))⁻¹ •
        (newVolume ∘ₘ (wp : Measure Ω)) := by
  rw [probabilityLawBarycenter_map _ (measurable_uniformNewRootLaw newVolume hArea)]
  exact area_biased_barycenter_eq_normalized_new_volume wp newVolume
    (Filter.Eventually.of_forall hArea)

/-- Area-biased barycenter identity for the actual source, whose
volume readout is almost-everywhere measurable under the WP law. -/
theorem new_area_biased_root_barycenter_of_aemeasurable
    (wp : ProbabilityMeasure Ω) (newVolume : Ω → Measure X)
    (hVolume : AEMeasurable newVolume (wp : Measure Ω))
    (hArea : ∀ s, newVolume s univ ≠ 0 ∧ newVolume s univ ≠ ⊤)
    (hMeanPos : (∫⁻ s, newVolume s univ ∂(wp : Measure Ω)) ≠ 0)
    (hMeanFinite : (∫⁻ s, newVolume s univ ∂(wp : Measure Ω)) ≠ ⊤) :
    (probabilityLawBarycenter ((newAreaBiasedSurfaceLaw wp newVolume hMeanPos hMeanFinite).map
      (uniformNewRootLaw newVolume hArea)) : Measure X) =
      (∫⁻ s, newVolume s univ ∂(wp : Measure Ω))⁻¹ •
        ((wp : Measure Ω).bind newVolume) := by
  let ξ := newAreaBiasedSurfaceLaw wp newVolume hMeanPos hMeanFinite
  let q := uniformNewRootLaw newVolume hArea
  have hq : AEMeasurable q (wp : Measure Ω) := aemeasurable_uniformNewRootLaw hVolume hArea
  have hqξ : AEMeasurable q (ξ : Measure Ω) :=
    hq.mono_ac (newAreaBiasedSurfaceLaw_absolutelyContinuous wp newVolume hMeanPos hMeanFinite)
  have hqMeasure : AEMeasurable (fun s => (q s : Measure X)) (ξ : Measure Ω) :=
    probability_law_toMeasure_measurable.comp_aemeasurable hqξ
  change (probabilityLawBarycenter (ξ.map q) : Measure X) = _
  rw [probabilityLawBarycenter_map_of_aemeasurable ξ hqξ]
  ext A hA
  have hRead : AEMeasurable (fun s => (q s : Measure X) A) (wp : Measure Ω) :=
    (Measure.measurable_coe hA).comp_aemeasurable
      (probability_law_toMeasure_measurable.comp_aemeasurable hq)
  have hMass : AEMeasurable (fun s => newVolume s univ) (wp : Measure Ω) :=
    (Measure.measurable_coe MeasurableSet.univ).comp_aemeasurable hVolume
  rw [Measure.bind_apply hA hqMeasure, Measure.smul_apply, Measure.bind_apply hA hVolume]
  change (∫⁻ s, (q s : Measure X) A ∂((∫⁻ s, newVolume s univ ∂(wp : Measure Ω))⁻¹ •
    (wp : Measure Ω).withDensity (fun s => newVolume s univ))) = _
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul₀ hMass hRead]
  congr 1
  apply lintegral_congr
  intro s
  change newVolume s univ * (((newVolume s univ)⁻¹ • newVolume s) A) = newVolume s A
  rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (hArea s).1 (hArea s).2, one_mul]

end VolumeKernel

/-- The compact deterministic limit argument applied to the actual
area-biased laws built from the new-volume kernels. The deterministic
hypothesis is tested on uniform new roots of a sequence of surfaces. -/
theorem exists_dense_endpoint_new_root_limit_null_of_aemeasurable_volume
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [BorelSpace (ProbabilityMeasure X)]
    [HasOuterApproxClosed (ProbabilityMeasure X)] [FirstCountableTopology (ProbabilityMeasure X)]
    [T2Space (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure X))]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (wp : ∀ n, ProbabilityMeasure (Ω n)) (newVolume : ∀ n, Ω n → Measure X)
    (hVolume : ∀ n, AEMeasurable (newVolume n) (wp n : Measure (Ω n)))
    (hArea : ∀ n s, newVolume n s univ ≠ 0 ∧ newVolume n s univ ≠ ⊤)
    (hMeanPos : ∀ n, (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n))) ≠ 0)
    (hMeanFinite : ∀ n, (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n))) ≠ ⊤)
    {C : Set (ProbabilityMeasure X)} (hC : IsCompact C)
    (hKC : ∀ n s, uniformNewRootLaw (newVolume n) (hArea n) s ∈ C)
    (newLaw : ℕ → ProbabilityMeasure X)
    (hNewLaw : ∀ n, (newLaw n : Measure X) =
      (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n)))⁻¹ •
        (newVolume n ∘ₘ (wp n : Measure (Ω n))))
    {A : Set X} (hA : ∀ μ : ProbabilityMeasure X, NullMeasurableSet A (μ : Measure X))
    (hDet : ∀ (n : ℕ → ℕ) (s : ∀ m, Ω (n m)) (ν : ProbabilityMeasure X),
      Tendsto n atTop atTop →
      Tendsto (fun m => uniformNewRootLaw (newVolume (n m)) (hArea (n m)) (s m)) atTop (𝓝 ν) →
      (ν : Measure X) A = 0) :
    ∃ (φ : ℕ → ℕ) (newLimit : ProbabilityMeasure X), StrictMono φ ∧
      Tendsto (newLaw ∘ φ) atTop (𝓝 newLimit) ∧ (newLimit : Measure X) A = 0 := by
  let q (n : ℕ) := uniformNewRootLaw (newVolume n) (hArea n)
  let η (n : ℕ) := (newAreaBiasedSurfaceLaw (wp n) (newVolume n)
    (hMeanPos n) (hMeanFinite n)).map (q n)
  have hRoot (n : ℕ) : probabilityLawBarycenter (η n) = newLaw n := by
    apply Subtype.ext
    exact (new_area_biased_root_barycenter_of_aemeasurable (wp n) (newVolume n) (hVolume n) (hArea n)
      (hMeanPos n) (hMeanFinite n)).trans (hNewLaw n).symm
  have hSupp (n : ℕ) (Z : Set (ProbabilityMeasure X)) (hZ : IsClosed Z)
      (hZContains : range (q n) ⊆ Z) : (η n : Measure (ProbabilityMeasure X)) Zᶜ = 0 := by
    let ξ := newAreaBiasedSurfaceLaw (wp n) (newVolume n) (hMeanPos n) (hMeanFinite n)
    have hq : AEMeasurable (q n) (ξ : Measure (Ω n)) :=
      (aemeasurable_uniformNewRootLaw (hVolume n) (hArea n)).mono_ac
        (newAreaBiasedSurfaceLaw_absolutelyContinuous (wp n) (newVolume n)
          (hMeanPos n) (hMeanFinite n))
    change ((ξ.map (q n) : ProbabilityMeasure (ProbabilityMeasure X)) : Measure _) Zᶜ = 0
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply_of_aemeasurable hq hZ.measurableSet.compl]
    have hPre : (q n) ⁻¹' Zᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro s hs
      exact hs (hZContains (mem_range_self s))
    rw [hPre, measure_empty]
  have hLimit (n : ℕ → ℕ) (u : ℕ → ProbabilityMeasure X)
      (ν : ProbabilityMeasure X) (hn : Tendsto n atTop atTop)
      (hu : ∀ m, u m ∈ range (q (n m))) (hν : Tendsto u atTop (𝓝 ν)) : (ν : Measure X) A = 0 := by
    choose s hs using hu
    apply hDet n s ν hn
    change Tendsto (fun m => q (n m) (s m)) atTop (𝓝 ν)
    rw [show (fun m => q (n m) (s m)) = u from funext hs]
    exact hν
  obtain ⟨φ,μ,hφ,hμ,hNull⟩ := exists_dense_endpoint_mixture_limit_null_of_closed_support
    (fun n => range (q n)) hC (fun n => range_subset_iff.mpr (hKC n)) η hSupp hA hLimit
  refine ⟨φ,μ,hφ,?_,hNull⟩
  change Tendsto (fun n => newLaw (φ n)) atTop (𝓝 μ)
  simpa only [hRoot] using hμ

/-- The compact deterministic limit argument applied to the actual
area-biased laws built from the new-volume kernels. The deterministic
hypothesis is tested on uniform new roots of a sequence of surfaces. -/
theorem dense_endpoint_new_root_limit_null_of_aemeasurable_volume
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [BorelSpace (ProbabilityMeasure X)]
    [HasOuterApproxClosed (ProbabilityMeasure X)] [FirstCountableTopology (ProbabilityMeasure X)]
    [T2Space (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure X))]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (wp : ∀ n, ProbabilityMeasure (Ω n)) (newVolume : ∀ n, Ω n → Measure X)
    (hVolume : ∀ n, AEMeasurable (newVolume n) (wp n : Measure (Ω n)))
    (hArea : ∀ n s, newVolume n s univ ≠ 0 ∧ newVolume n s univ ≠ ⊤)
    (hMeanPos : ∀ n, (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n))) ≠ 0)
    (hMeanFinite : ∀ n, (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n))) ≠ ⊤)
    {C : Set (ProbabilityMeasure X)} (hC : IsCompact C)
    (hKC : ∀ n s, uniformNewRootLaw (newVolume n) (hArea n) s ∈ C)
    (newLaw : ℕ → ProbabilityMeasure X) (newLimit : ProbabilityMeasure X)
    (hNew : Tendsto newLaw atTop (𝓝 newLimit))
    (hNewLaw : ∀ n, (newLaw n : Measure X) =
      (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n)))⁻¹ •
        (newVolume n ∘ₘ (wp n : Measure (Ω n))))
    {A : Set X} (hA : MeasurableSet A)
    (hDet : ∀ (n : ℕ → ℕ) (s : ∀ m, Ω (n m)) (ν : ProbabilityMeasure X),
      Tendsto n atTop atTop →
      Tendsto (fun m => uniformNewRootLaw (newVolume (n m)) (hArea (n m)) (s m)) atTop (𝓝 ν) →
      (ν : Measure X) A = 0) :
    (newLimit : Measure X) A = 0 := by
  obtain ⟨φ,μ,hφ,hLim,hNull⟩ := exists_dense_endpoint_new_root_limit_null_of_aemeasurable_volume
    Ω wp newVolume hVolume hArea hMeanPos hMeanFinite hC hKC newLaw hNewLaw
    (fun _ => hA.nullMeasurableSet) hDet
  have he : newLimit = μ := tendsto_nhds_unique (hNew.comp hφ.tendsto_atTop) hLim
  exact he.symm ▸ hNull

/-- The compact deterministic limit argument for measurable volume kernels. -/
theorem dense_endpoint_new_root_limit_null_of_compact_deterministic_limits
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [BorelSpace (ProbabilityMeasure X)]
    [HasOuterApproxClosed (ProbabilityMeasure X)] [FirstCountableTopology (ProbabilityMeasure X)]
    [T2Space (ProbabilityMeasure X)]
    [FirstCountableTopology (ProbabilityMeasure (ProbabilityMeasure X))]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (wp : ∀ n, ProbabilityMeasure (Ω n)) (newVolume : ∀ n, Kernel (Ω n) X)
    (hArea : ∀ n s, newVolume n s univ ≠ 0 ∧ newVolume n s univ ≠ ⊤)
    (hMeanPos : ∀ n, (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n))) ≠ 0)
    (hMeanFinite : ∀ n, (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n))) ≠ ⊤)
    {C : Set (ProbabilityMeasure X)} (hC : IsCompact C)
    (hKC : ∀ n s, uniformNewRootLaw (newVolume n) (hArea n) s ∈ C)
    (newLaw : ℕ → ProbabilityMeasure X) (newLimit : ProbabilityMeasure X)
    (hNew : Tendsto newLaw atTop (𝓝 newLimit))
    (hNewLaw : ∀ n, (newLaw n : Measure X) =
      (∫⁻ s, newVolume n s univ ∂(wp n : Measure (Ω n)))⁻¹ •
        (newVolume n ∘ₘ (wp n : Measure (Ω n))))
    {A : Set X} (hA : MeasurableSet A)
    (hDet : ∀ (n : ℕ → ℕ) (s : ∀ m, Ω (n m)) (ν : ProbabilityMeasure X),
      Tendsto n atTop atTop →
      Tendsto (fun m => uniformNewRootLaw (newVolume (n m)) (hArea (n m)) (s m)) atTop (𝓝 ν) →
      (ν : Measure X) A = 0) :
    (newLimit : Measure X) A = 0 :=
  dense_endpoint_new_root_limit_null_of_aemeasurable_volume Ω wp (fun n => newVolume n)
    (fun n => (newVolume n).aemeasurable) hArea hMeanPos hMeanFinite hC hKC newLaw newLimit
    hNew hNewLaw hA hDet

end WP.V5.Local.ConformalWitness.DenseEndpoint
