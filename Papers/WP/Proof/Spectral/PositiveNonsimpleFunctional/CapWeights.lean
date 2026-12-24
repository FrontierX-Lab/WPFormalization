import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Definitions
import Papers.WP.Proof.Spectral.Huang.Nonsimple.ActualCoefficientMeasurability
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.NonsimpleFunctional
open WP WP.External WP.V5.Spectral.RetainedProof WP.Task2.CoefficientsWindows
open WP.V5.CoefficientsVolume.PlanarCap Set Filter MeasureTheory

lemma density_saddle_mem (lam : ℝ) (hlam : 0<lam) :
    XR (densityY lam)∈Ioo (0 : ℝ) xCritical := by
  simpa only [show 2*(lam/2)=lam by ring] using
    (WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1

/-- The positive-orthant integrand is exactly the original physical formula. -/
theorem capWeight_eq_source (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) {k : ℕ} (L : Fin k → ℝ) (hL : ∀i,0<L i) :
    capWeight P G lam L =
      (∑j : Fin k, boundaryFactor (densityY lam) (L j) *
        ∏ i ∈ Finset.univ.erase j, (planarCapSeries P G (L i) (XR (densityY lam))).re) *
          ∏i,L i := by
  simp only [capWeight,max_eq_left (hL _).le]

/-- Actual cap series is Borel in clipped physical length, by its actual WP
coefficients. No Borel representative is substituted for a fibre function. -/
theorem cap_clipped_measurable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (x : ℝ) (hx : x∈Ico (0 : ℝ) xCritical) :
    Measurable (fun L : ℝ => (planarCapSeries P G (max L 0) x).re) := by
  have hc (j : ℕ) : Measurable (fun L : ℝ => capCoefficient P G (max L 0) j) := by
    have hm : Measurable (fun L : ℝ => capLengths j (max L 0)) := by
      apply Measurable.of_eval
      intro i
      unfold capLengths
      split_ifs <;> fun_prop
    have hp (L : ℝ) (i : Fin (j+3)) : 0≤capLengths j (max L 0) i := by
      unfold capLengths
      split_ifs
      · exact le_max_right _ _
      · rfl
    exact (wpVolume_comp_measurable G 0 (j+3) (by unfold Stable;omega) _ hm hp).div_const _
  apply measurable_of_tendsto_metrizable
    (f := fun n L => ∑j∈Finset.range n,capCoefficient P G (max L 0) j*x^(j+2))
  · intro n
    exact Finset.measurable_fun_sum _ (fun j _ => (hc j).mul_const _)
  · apply tendsto_pi_nhds.mpr
    intro L
    exact (cap_real_hasSum P G (max L 0) x (le_max_right _ _) hx).tendsto_sum_nat

/-- One genuine bound valid up to the actual critical cap endpoint, uniform
in the physical length box; the source density itself remains positive finite. -/
theorem cap_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (R : ℝ) :
    ∃M : ℝ, 1≤M ∧ ∀x∈Ico (0 : ℝ) xCritical,∀L∈Icc (0 : ℝ) R,
      |(planarCapSeries P G L x).re|≤M := by
  let M0 := ∑'j : ℕ,Real.exp (R/2)*WP.RandomGeometry.primitivePlanarWeight P (j+2)*xCritical^(j+2)
  have hmajor := cap_majorant_summable P R xCritical ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩
  refine ⟨max 1 M0,le_max_left _ _,?_⟩
  intro x hx L hL
  have hs := cap_real_hasSum P G L x hL.1 hx
  have hn : 0≤(planarCapSeries P G L x).re := by
    rw [←hs.tsum_eq]
    exact tsum_nonneg (fun j => mul_nonneg (cap_coefficient_nonneg P G L j) (pow_nonneg hx.1 _))
  rw [abs_of_nonneg hn]
  apply le_trans _ (le_max_right _ _)
  change (planarCapSeries P G L x).re≤M0
  rw [←hs.tsum_eq]
  apply hs.summable.tsum_le_tsum _ hmajor
  intro j
  have hz : ‖(x : ℂ)‖≤xCritical := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2.le
  have hb := cap_term_norm_bound P G L R xCritical hL WP.Analysis.xCritical_pos_parameter.le j x hz
  simpa only [capTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cap_coefficient_nonneg P G L j),norm_pow,abs_of_nonneg hx.1] using hb

/-- Only actual cap/Bessel quantities occur. The bound is produced before
ALL positive densities and physical boundary vectors in the fixed box. -/
theorem capWeight_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (k : ℕ) (R : ℝ) :
    ∃C : ℝ,0<C ∧ ∀lam : ℝ,0<lam → ∀L∈Icc (fun _ : Fin k => (0 : ℝ)) (fun _=>R),
      |capWeight P G lam L|≤C := by
  obtain ⟨M,hM,hcap⟩ := cap_box_bound P G R
  obtain ⟨B,hB,hb⟩ := boundaryFactor_uniform_compact_bound R
  let q : (Fin k→ℝ)×((Fin k→ℝ)×(Fin k→ℝ)) → ℝ := fun e =>
    (∑j : Fin k,e.1 j*∏i∈Finset.univ.erase j,e.2.1 i)*∏i,e.2.2 i
  have hq : Continuous q := by unfold q;fun_prop
  let box : Set ((Fin k→ℝ)×((Fin k→ℝ)×(Fin k→ℝ))) :=
    Icc (fun _=> -B) (fun _=>B) ×ˢ
      (Icc (fun _=> -M) (fun _=>M) ×ˢ Icc (fun _=>0) (fun _=>R))
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C,hC⟩ := hbox.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro lam hlam L hL
  let bv : Fin k→ℝ := fun i=>boundaryFactor (densityY lam) (L i)
  let cv : Fin k→ℝ := fun i=>(planarCapSeries P G (L i) (XR (densityY lam))).re
  have hY : densityY lam∈Icc (0 : ℝ) y₀ :=
    ⟨(WP.Analysis.densityY_spec lam hlam.le).1.1,(WP.Analysis.densityY_spec lam hlam.le).1.2.le⟩
  have hv : (bv,cv,L)∈box := by
    refine ⟨⟨?_,?_⟩,⟨⟨?_,?_⟩,hL⟩⟩
    · intro i
      exact (neg_nonpos.mpr hB.le).trans (boundaryFactor_pos _ _).le
    · intro i
      exact hb _ hY _ ⟨hL.1 i,hL.2 i⟩
    · intro i
      exact (abs_le.mp (hcap _ ⟨(density_saddle_mem lam hlam).1.le,(density_saddle_mem lam hlam).2⟩ _ ⟨hL.1 i,hL.2 i⟩)).1
    · intro i
      exact (abs_le.mp (hcap _ ⟨(density_saddle_mem lam hlam).1.le,(density_saddle_mem lam hlam).2⟩ _ ⟨hL.1 i,hL.2 i⟩)).2
  have he : capWeight P G lam L=q (bv,cv,L) := by
    simp only [capWeight,q,bv,cv,max_eq_left (hL.1 _)]
  rw [he]
  have hz : |q (bv,cv,L)|≤C := by simpa only [Real.norm_eq_abs] using hC _ hv
  exact hz.trans (le_max_right _ _)

/-- Actual root/cap weight is Borel on all length vectors, including its
explicit zero-orthant extension. The asserted density range is unchanged. -/
theorem capWeight_measurable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (hlam : 0<lam) (k : ℕ) :
    Measurable (fun L : Fin k→ℝ => capWeight P G lam L) := by
  have hY : densityY lam∈Icc (0 : ℝ) y₀ :=
    ⟨(WP.Analysis.densityY_spec lam hlam.le).1.1,(WP.Analysis.densityY_spec lam hlam.le).1.2.le⟩
  have hb : Continuous (fun t : ℝ => boundaryFactor (densityY lam) t) := by
    simpa only [Function.comp_def,id] using boundaryFactor_joint_continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ => (⟨densityY lam,hY⟩ : Icc (0 : ℝ) y₀))).prodMk continuous_id)
  have hbi (i : Fin k) : Measurable (fun L : Fin k→ℝ => boundaryFactor (densityY lam) (max (L i) 0)) :=
    hb.measurable.comp ((measurable_pi_apply i).max measurable_const)
  have hci (i : Fin k) : Measurable (fun L : Fin k→ℝ =>
      (planarCapSeries P G (max (L i) 0) (XR (densityY lam))).re) :=
    (cap_clipped_measurable P G _ ⟨(density_saddle_mem lam hlam).1.le,(density_saddle_mem lam hlam).2⟩).comp
      (measurable_pi_apply i)
  unfold capWeight
  exact (Finset.measurable_fun_sum _ (fun j _ =>
    (hbi j).mul (Finset.measurable_fun_prod _ (fun i _ => hci i)))).mul (by fun_prop)

/-- At every fixed physical length vector, ALL cap/root factors vary
continuously with the original positive density; no continuity of a native
filling representative in density is required. -/
theorem capWeight_continuousOn (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (L : Fin k→ℝ) :
    ContinuousOn (fun lam : ℝ => capWeight P G lam L) (Ioi (0 : ℝ)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hY : Continuous (fun lam : Ioi (0 : ℝ) => densityY (lam : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mp
      (WP.Analysis.chain_densityY_continuousOn.mono Ioi_subset_Ici_self)
  have hx : Continuous (fun lam : Ioi (0 : ℝ) => XR (densityY (lam : ℝ))) := XR_continuous.comp hY
  let Y : Ioi (0 : ℝ) → Icc (0 : ℝ) y₀ := fun lam =>
    ⟨densityY lam,⟨(WP.Analysis.densityY_spec _ lam.property.le).1.1,
      (WP.Analysis.densityY_spec _ lam.property.le).1.2.le⟩⟩
  have hYs : Continuous Y := hY.subtype_mk _
  have hb (i : Fin k) : Continuous (fun lam : Ioi (0 : ℝ) => boundaryFactor (densityY lam) (max (L i) 0)) := by
    simpa only [Function.comp_def,Y] using boundaryFactor_joint_continuous.comp (hYs.prodMk continuous_const)
  have hxC : Continuous (fun lam : Ioi (0 : ℝ) => (XR (densityY lam) : ℂ)) :=
    Complex.continuous_ofReal.comp hx
  have hc (i : Fin k) : Continuous (fun lam : Ioi (0 : ℝ) =>
      (planarCapSeries P G (max (L i) 0) (XR (densityY lam))).re) := by
    have hcc : Continuous (fun lam : Ioi (0 : ℝ) =>
        planarCapSeries P G (max (L i) 0) (XR (densityY lam))) := by
      apply continuous_iff_continuousAt.mpr
      intro lam
      have hball : (XR (densityY lam) : ℂ)∈Metric.ball (0 : ℂ) xCritical := by
        simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
          abs_of_pos (density_saddle_mem lam lam.property).1] using (density_saddle_mem lam lam.property).2
      have hp := ((cap_analytic P G (max (L i) 0) (le_max_right _ _)) _ hball).continuousAt
      simpa only [Function.comp_def] using
        hp.comp (f := fun nu : Ioi (0 : ℝ) => (XR (densityY nu) : ℂ)) (x := lam) hxC.continuousAt
    exact Complex.continuous_re.comp hcc
  change Continuous (fun lam : Ioi (0 : ℝ) =>
    (∑j : Fin k,boundaryFactor (densityY lam) (max (L j) 0)*
      ∏i∈Finset.univ.erase j,(planarCapSeries P G (max (L i) 0) (XR (densityY lam))).re)*∏i,L i)
  exact (continuous_finsetSum _ (fun j _ =>
    (hb j).mul (continuous_finsetProd _ (fun i _ => hc i)))).mul continuous_const

/-- Integer power a-1, including the actual inverse saddle when a=0. -/
theorem prefactor_continuousOn (a k : ℕ) :
    ContinuousOn (fun lam : ℝ => lam*(XR (densityY lam))^((a : ℤ)-1)/
      ((a.factorial : ℝ)*(k.factorial : ℝ)*(2*Real.pi^2)^k)) (Ioi (0 : ℝ)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hY : Continuous (fun lam : Ioi (0 : ℝ) => densityY (lam : ℝ)) :=
    continuousOn_iff_continuous_domRestrict.mp
      (WP.Analysis.chain_densityY_continuousOn.mono Ioi_subset_Ici_self)
  have hx := XR_continuous.comp hY
  exact (continuous_subtype_val.mul
    (hx.zpow₀ ((a : ℤ)-1) (fun lam => Or.inl (density_saddle_mem lam lam.property).1.ne'))).div_const _

end WP.V5.Stage1.NonsimpleFunctional
