import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.PeriodicLocalL2
import Papers.WP.Proof.Spectral.WeakGradientLocalL2.Closedness

/-! Compact weak test pairings on the two original strips adjacent to a seam. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem cylinder_strips_measure_split {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (S : Set ℝ) :
    (volume : Measure Plane).restrict (Ioo a b ×ˢ S) =
      volume.restrict (Ioo a c ×ˢ S) + volume.restrict (Ioo c b ×ˢ S) := by
  simp_rw [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Ioc]
  rw [← Measure.add_prod, ← Measure.restrict_union
    (Ioc_disjoint_Ioc_of_le (le_refl c)) measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hac hcb]

theorem cylinder_open_measure_split {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    (volume : Measure Plane).restrict (openCylinder a b) =
      volume.restrict (openCylinder a c) + volume.restrict (openCylinder c b) := by
  have eq (lo hi : ℝ) : openCylinder lo hi = Ioo lo hi ×ˢ (univ : Set ℝ) := by
    ext p
    simp [openCylinder]
  simpa only [← eq] using cylinder_strips_measure_split hac hcb (univ : Set ℝ)

theorem cylinderGlue_periodic {c : ℝ} {f g : Plane → ℂ}
    (hf : cylinderPeriodic f) (hg : cylinderPeriodic g) : cylinderPeriodic (cylinderGlue c f g) := by
  intro r θ
  by_cases h : r ≤ c <;> simp [cylinderGlue, h, hf r θ, hg r θ]

private theorem cylinderGlue_eq_left_on_strip {a c : ℝ} (f g : Plane → ℂ) :
    EqOn (cylinderGlue c f g) f (openCylinder a c) := by
  intro p hp
  exact ite_eq_left hp.2.le

private theorem cylinderGlue_eq_right_on_strip {c b : ℝ} (f g : Plane → ℂ) :
    EqOn (cylinderGlue c f g) g (openCylinder c b) := by
  intro p hp
  exact ite_eq_right (not_le.mpr hp.1)

theorem cylinderGlue_memLp_cell {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f g : Plane → ℂ} (hf : MemLp f 2 (cylinderMeasure a c))
    (hg : MemLp g 2 (cylinderMeasure c b)) : MemLp (cylinderGlue c f g) 2 (cylinderMeasure a b) := by
  have fL : MemLp (cylinderGlue c f g) 2 (cylinderMeasure a c) := by
    apply (memLp_congr_ae ?_).mpr hf
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
    exact cylinderGlue_eq_left_on_strip f g hp.1
  have fR : MemLp (cylinderGlue c f g) 2 (cylinderMeasure c b) := by
    apply (memLp_congr_ae ?_).mpr hg
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
    exact cylinderGlue_eq_right_on_strip f g hp.1
  unfold cylinderMeasure cylinderCell
  rw [cylinder_strips_measure_split hac hcb]
  exact (memLp_two_iff_integrable_sq_norm (fL.aestronglyMeasurable.add_measure fR.aestronglyMeasurable)).mpr
    (((memLp_two_iff_integrable_sq_norm fL.aestronglyMeasurable).mp fL).add_measure
      ((memLp_two_iff_integrable_sq_norm fR.aestronglyMeasurable).mp fR))

private theorem compact_strip_test_memLp {a b : ℝ} {f : Plane → ℂ}
    (hf : cylinderPeriodic f) (hL : MemLp f 2 (cylinderMeasure a b))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    let K := tsupport ψ ∩ openCylinder a b
    MemLp f 2 (volume.restrict K) ∧ MemLp (fun p => (ψ p : ℂ)) 2 (volume.restrict K) := by
  let K := tsupport ψ ∩ openCylinder a b
  have hK : Bornology.IsBounded (Prod.snd '' K) :=
    (hc.image continuous_snd).isBounded.subset (image_mono inter_subset_left)
  refine ⟨periodic_memLp_bounded_strip hK inter_subset_right hf hL, ?_⟩
  exact (WP.V5.Spectral.WeakL2Closed.real_continuous_compact_memLp _ hc ψ hψ).mono_measure
    (Measure.restrict_mono inter_subset_left le_rfl)

private theorem integrable_cylinder_test {a b : ℝ} {f : Plane → ℂ}
    (hf : cylinderPeriodic f) (hL : MemLp f 2 (cylinderMeasure a b))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    IntegrableOn (fun p => f p * (ψ p : ℂ)) (openCylinder a b) volume := by
  let U := openCylinder a b
  let K := tsupport ψ ∩ U
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)
  have hK : MeasurableSet K := (isClosed_tsupport ψ).measurableSet.inter hU.measurableSet
  obtain ⟨hF, hTest⟩ := compact_strip_test_memLp hf hL hψ hc
  let q (p : Plane) := f p * (ψ p : ℂ)
  have hq : Integrable q (volume.restrict K) := hF.integrable_mul hTest
  have hQ : Integrable (K.indicator q) volume := (integrable_indicator_iff hK).mpr hq
  apply (hQ.mono_measure Measure.restrict_le_self).congr
  filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
  by_cases hSupport : p ∈ tsupport ψ
  · exact indicator_of_mem (show p ∈ K from ⟨hSupport, hp⟩) _
  · simp [q, image_eq_zero_of_notMem_tsupport hSupport, K, hSupport]

theorem periodic_strip_test_pairing_tendsto {a b : ℝ} {F : ℕ → Plane → ℂ} {f : Plane → ℂ}
    (hP : ∀ n, cylinderPeriodic (F n)) (hf : cylinderPeriodic f)
    (hLs : ∀ n, MemLp (F n) 2 (cylinderMeasure a b)) (hL : MemLp f 2 (cylinderMeasure a b))
    (h : Tendsto (fun n => eLpNorm (F n - f) 2 (cylinderMeasure a b)) atTop (𝓝 0))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ p in openCylinder a b, F n p * (ψ p : ℂ)) atTop
      (𝓝 (∫ p in openCylinder a b, f p * (ψ p : ℂ))) := by
  let U := openCylinder a b
  let K := tsupport ψ ∩ U
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)
  have hKb : Bornology.IsBounded (Prod.snd '' K) :=
    (hc.image continuous_snd).isBounded.subset (image_mono inter_subset_left)
  have hPa := tendsto_periodic_eLpNorm_bounded_strip hKb inter_subset_right
    (fun n r θ => by simp only [Pi.sub_apply, hP n r θ, hf r θ])
    (fun n => (hLs n).sub hL) h
  let hF' (n : ℕ) := (compact_strip_test_memLp (hP n) (hLs n) hψ hc).1
  obtain ⟨hf', hTest⟩ := compact_strip_test_memLp hf hL hψ hc
  have ht : Tendsto (fun n => (hF' n).toLp (F n)) atTop (𝓝 (hf'.toLp f)) :=
    tendsto_iff_edist_tendsto_0.mpr (by simpa only [Lp.edist_toLp_toLp] using hPa)
  have hEq (g : Plane → ℂ) : (∫ p in U, g p * (ψ p : ℂ)) = ∫ p in K, g p * (ψ p : ℂ) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet inter_subset_right
    intro p hp
    have hzero := image_eq_zero_of_notMem_tsupport (fun h => hp.2 ⟨h, hp.1⟩)
    simp [hzero]
  change Tendsto (fun n => ∫ p in U, F n p * (ψ p : ℂ)) atTop
    (𝓝 (∫ p in U, f p * (ψ p : ℂ)))
  rw [show (fun n => ∫ p in U, F n p * (ψ p : ℂ)) =
    (fun n => ∫ p in K, F n p * (ψ p : ℂ)) from funext (fun n => hEq (F n)), hEq f]
  exact WP.V5.Spectral.WeakL2Closed.test_pairing_tendsto _ F f hF' hf' ht ψ hTest

theorem cylinderGlue_integral_test {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {f g : Plane → ℂ} (hf : cylinderPeriodic f) (hg : cylinderPeriodic g)
    (hL : MemLp f 2 (cylinderMeasure a c)) (hR : MemLp g 2 (cylinderMeasure c b))
    {ψ : Plane → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    (∫ p in openCylinder a b, cylinderGlue c f g p * (ψ p : ℂ)) =
      (∫ p in openCylinder a c, f p * (ψ p : ℂ)) + ∫ p in openCylinder c b, g p * (ψ p : ℂ) := by
  have ho (lo hi : ℝ) : IsOpen (openCylinder lo hi) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hL' : (fun p => cylinderGlue c f g p * (ψ p : ℂ)) =ᵐ[volume.restrict (openCylinder a c)]
      fun p => f p * (ψ p : ℂ) := by
    filter_upwards [ae_restrict_mem (ho a c).measurableSet] with p hp
    rw [cylinderGlue_eq_left_on_strip f g hp]
  have hR' : (fun p => cylinderGlue c f g p * (ψ p : ℂ)) =ᵐ[volume.restrict (openCylinder c b)]
      fun p => g p * (ψ p : ℂ) := by
    filter_upwards [ae_restrict_mem (ho c b).measurableSet] with p hp
    rw [cylinderGlue_eq_right_on_strip f g hp]
  have hIf := (integrable_cylinder_test hf hL hψ hc).congr hL'.symm
  have hIg := (integrable_cylinder_test hg hR hψ hc).congr hR'.symm
  rw [cylinder_open_measure_split hac hcb, integral_add_measure hIf hIg,
    integral_congr_ae hL', integral_congr_ae hR']

end WP.V5.Stage1.FermiCollar
