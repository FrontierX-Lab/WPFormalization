import Papers.WP.Proof.Local.BrownianBarrier

/-! A conditional estimate at the first visit on a finite grid, followed
by countable approximation and continuity of paths. The visiting times
need not have a fixed mesh or be bounded in advance. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

local notation "Q" => OrbitSurface Γ
local notation "Ω" => NativeBrownianPath Γ

local instance BrownianLastVisitsMeasurable : MeasurableSpace Ω := borel Ω
local instance BrownianLastVisitsBorel : BorelSpace Ω := ⟨rfl⟩

namespace BrownianEstimates.Barrier

variable {ν : Measure (NativeBrownianPath Γ)} [IsProbabilityMeasure ν]
variable {K : Set (OrbitSurface Γ)} (br : Barrier (Γ := Γ) ν K)

private theorem int_F (a : ℝ≥0) : Integrable (fun w : Ω => br.F (w a)) ν :=
  eval_int ν br.hF ⟨1, fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (br.hF01 q).1]
    exact (br.hF01 q).2⟩ a

private theorem int_v (a : ℝ≥0) : Integrable (fun w : Ω => br.v (w a)) ν :=
  eval_int ν br.hv ⟨1, fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (br.hv01 q).1]
    exact (br.hv01 q).2⟩ a

def hit (J : Finset ℝ≥0) : Set Ω :=
  {w | ∃ r ∈ J, (1 : ℝ) / 2 < br.v (w r)}

private theorem first_visit (J : Finset ℝ≥0) (s t : ℝ≥0) (hst : s ≤ t)
    (hJ : ∀ r ∈ J, r ∈ Icc s t)
    (A : Set Ω) (hA : MeasurableSet[nativeBrownianFiltration Γ s] A) :
    (∫ w in A, br.F (w t) ∂ν) + (br.c / 2) * ν.real (A ∩ br.hit J) ≤
      (∫ w in A, br.F (w s) ∂ν) + br.c * (∫ w in A, br.v (w t) ∂ν) := by
  induction J using Finset.induction_on_min generalizing s A with
  | empty =>
    have he : br.hit ∅ = ∅ := by simp [hit]
    rw [he, inter_empty, measureReal_empty, mul_zero, add_zero]
    exact (br.dec hst hA).trans (le_add_of_nonneg_right
      (mul_nonneg br.hc.le (integral_nonneg (fun _ => (br.hv01 _).1))))
  | insert r J hr ih =>
    have hr' := hJ r (Finset.mem_insert_self r J)
    have hJ' (a : ℝ≥0) (ha : a ∈ J) : a ∈ Icc r t :=
      ⟨(hr a ha).le, (hJ a (Finset.mem_insert_of_mem ha)).2⟩
    let U := A ∩ {w : Ω | (1 : ℝ) / 2 < br.v (w r)}
    have ha : MeasurableSet[nativeBrownianFiltration Γ r] A :=
      (nativeBrownianFiltration Γ).mono hr'.1 _ hA
    have hu : MeasurableSet[nativeBrownianFiltration Γ r] U :=
      ha.inter ((br.hv.measurable.comp (eval_measurable r)) measurableSet_Ioi)
    have hu' := (nativeBrownianFiltration Γ).le r _ hu
    have hsub : U ⊆ A := inter_subset_left
    have hsub' : A ∩ br.hit (insert r J) ⊆ U ∪ ((A \ U) ∩ br.hit J) := by
      rintro w ⟨hw, a, ha', hwa⟩
      by_cases hwu : w ∈ U
      · exact Or.inl hwu
      refine Or.inr ⟨⟨hw, hwu⟩, a, ?_, hwa⟩
      rcases Finset.mem_insert.mp ha' with rfl | h
      · exact False.elim (hwu ⟨hw, hwa⟩)
      exact h
    have hm := (measureReal_mono (μ := ν) hsub').trans (measureReal_union_le _ _)
    have hle : (∫ _ in U, (1 : ℝ) / 2 ∂ν) ≤ ∫ w in U, br.v (w r) ∂ν :=
      setIntegral_mono_on (integrable_const _) (br.int_v r).integrableOn hu' (fun _ hw => hw.2.le)
    rw [setIntegral_const, smul_eq_mul] at hle
    have hih := ih r hr'.2 hJ' (A \ U) (ha.diff hu)
    rw [setIntegral_sdiff hu' (br.int_F t).integrableOn hsub,
      setIntegral_sdiff hu' (br.int_F r).integrableOn hsub,
      setIntegral_sdiff hu' (br.int_v t).integrableOn hsub] at hih
    linear_combination hih + br.comp hr'.2 hu + br.dec hr'.1 hA +
      mul_le_mul_of_nonneg_left hm (half_pos br.hc).le +
      mul_le_mul_of_nonneg_left hle br.hc.le

private theorem late_grids {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℝ≥0, ∀ J : Finset ℝ≥0, (∀ a ∈ J, s ≤ a) → ν.real (br.hit J) ≤ ε := by
  let p := fun s : ℝ≥0 => ∫ w, br.F (w s) ∂ν
  have hb : BddBelow (range p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact integral_nonneg fun _ => (br.hF01 _).1
  have hc := br.hc
  have hδ : 0 < br.c * ε / 4 := by positivity
  obtain ⟨s, hs⟩ := exists_lt_of_ciInf_lt (f := p) (lt_add_of_pos_right (⨅ a, p a) hδ)
  refine ⟨s, fun J hJ => ?_⟩
  obtain ⟨t, ht, hv⟩ := br.small (max s (J.sup id)) (show 0 < ε / 4 by positivity)
  have ht' : ∀ a ∈ J, a ∈ Icc s t :=
    fun a ha => ⟨hJ a ha, (Finset.le_sup (f := id) ha).trans ((le_max_right _ _).trans ht)⟩
  have h := br.first_visit J s t ((le_max_left _ _).trans ht) ht' univ MeasurableSet.univ
  simp only [setIntegral_univ, univ_inter] at h
  change p t + br.c / 2 * ν.real (br.hit J) ≤ p s + br.c * (∫ w, br.v (w t) ∂ν) at h
  apply le_of_mul_le_mul_left _ (half_pos hc)
  linarith [ciInf_le hb t, mul_lt_mul_of_pos_left hv hc]

/-- Arbitrary late returns to the compact set force visits to an open
neighborhood at some countable dense family of times. -/
theorem escape (br : Barrier (Γ := Γ) ν K) : ∀ᵐ w ∂ν, ∀ᶠ t : ℝ≥0 in atTop, w t ∉ K := by
  classical
  let E := {w : Ω | ¬∀ᶠ t : ℝ≥0 in atTop, w t ∉ K}
  rw [ae_iff]
  change ν E = 0
  apply (measureReal_eq_zero_iff (measure_ne_top ν E)).mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) measureReal_nonneg
  rw [zero_add]
  obtain ⟨s, hs⟩ := br.late_grids he
  obtain ⟨d, hd, hdense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let D := d ∩ Ioi s
  have : Countable D := (hd.mono (inter_subset_left (t := Ioi s))).to_subtype
  let R := fun J : Finset D => br.hit (J.image Subtype.val)
  have hmono : Monotone R := by
    intro J L hJL w hw
    obtain ⟨r, hr, hwr⟩ := hw
    exact ⟨r, Finset.image_subset_image hJL hr, hwr⟩
  have hsub : E ⊆ ⋃ J, R J := by
    intro w hw
    obtain ⟨t, ht, hwt⟩ := frequently_atTop.mp (not_eventually.mp hw) (s + 1)
    have hst : s < t := (lt_add_one s).trans_le ht
    have hv : (1 : ℝ) / 2 < br.v (w t) := by
      rw [br.hK _ (not_not.mp hwt)]
      norm_num
    have ho : IsOpen (Ioi s ∩ {a : ℝ≥0 | (1 : ℝ) / 2 < br.v (w a)}) :=
      isOpen_Ioi.inter (isOpen_lt continuous_const (br.hv.comp w.continuous))
    obtain ⟨a, ha, hasa, hav⟩ := hdense.exists_mem_open ho ⟨t, hst, hv⟩
    let i : D := ⟨a, ha, hasa⟩
    exact mem_iUnion.mpr ⟨{i}, a, Finset.mem_image.mpr ⟨i, Finset.mem_singleton_self _, rfl⟩, hav⟩
  have hbound (J : Finset D) : ν (R J) ≤ ENNReal.ofReal ε := by
    have hJ : ν.real (R J) ≤ ε := by
      refine hs _ ?_
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact le_of_lt i.property.2
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν (R J))] using
      ENNReal.ofReal_le_ofReal hJ
  have hle : ν E ≤ ENNReal.ofReal ε := by
    apply (measure_mono hsub).trans
    rw [hmono.measure_iUnion]
    exact iSup_le hbound
  simpa only [measureReal_def, ENNReal.toReal_ofReal he.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

end BrownianEstimates.Barrier

/-- Brownian motion in the original quotient is transient whenever its
cusp filling is biholomorphic to the disk. No Green dichotomy is assumed. -/
theorem actual_brownian_transient_of_filled_disc_direct
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (B : NativeBrownianLaw Γ)
    (hDisk : Nonempty (CuspDiskFamily.FilledPoint Γ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ WP.V5.Local.unitDisc)) :
    NativeBrownianTransient Γ B := by
  intro o K hK
  have := B.isProbability o
  obtain ⟨br⟩ := BrownianEstimates.barrier_of_disk B o hK hDisk
  exact br.escape

end WP.V5.Local.ConformalWitness.AnchoredHull
