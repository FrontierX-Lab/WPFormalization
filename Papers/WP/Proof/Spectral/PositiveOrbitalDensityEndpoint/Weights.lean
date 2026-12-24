import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Definitions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.OrbitalEndpoint
open WP WP.External WP.Task2.CoefficientsWindows Set Filter MeasureTheory

lemma densityY_tendsto_closed : Tendsto densityY atTop (𝓝[Icc (0 : ℝ) y₀] y₀) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨WP.Analysis.densityY_tendsto_critical.mono_right nhdsWithin_le_nhds,?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
  exact ⟨(WP.Analysis.densityY_spec lam hlam).1.1,(WP.Analysis.densityY_spec lam hlam).1.2.le⟩

lemma parent_tendsto_closed :
    Tendsto (fun lam : ℝ=>XR (densityY lam)) atTop (𝓝[Icc (0 : ℝ) xCritical] xCritical) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨XR_continuous.continuousAt.tendsto.comp
    (WP.Analysis.densityY_tendsto_critical.mono_right nhdsWithin_le_nhds),?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact ⟨(PositiveFunctional.actual_density_normalization lam hlam).1.1.le,
    (PositiveFunctional.actual_density_normalization lam hlam).1.2.le⟩

lemma boundaryFactor_continuousOn_closed (L : ℝ) :
    ContinuousOn (fun Y : ℝ=>boundaryFactor Y L) (Icc (0 : ℝ) y₀) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun Y : Icc (0 : ℝ) y₀=>boundaryFactor (Y : ℝ) L)
  have hp : Continuous (fun Y : Icc (0 : ℝ) y₀=>(Y,L)) :=
    continuous_id.prodMk continuous_const
  simpa only [Function.comp_def] using boundaryFactor_joint_continuous.comp hp

lemma boundaryFactor_tendsto_critical (L : ℝ) :
    Tendsto (fun lam : ℝ=>boundaryFactor (densityY lam) L) atTop (𝓝 (boundaryFactor y₀ L)) :=
  ((boundaryFactor_continuousOn_closed L) y₀ ⟨y₀_pos.le,le_rfl⟩).tendsto.comp densityY_tendsto_closed

lemma cap_tendsto_critical (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (hL : 0≤L) :
    Tendsto (fun lam : ℝ=>(planarCapSeries P G L (XR (densityY lam))).re) atTop
      (𝓝 (planarCapSeries P G L xCritical).re) :=
  ((cap_real_continuousOn_closed P G L hL) xCritical
    ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩).tendsto.comp parent_tendsto_closed

lemma capWeight_tendsto_critical (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (L : Fin k→ℝ) :
    Tendsto (fun lam : ℝ=>NonsimpleFunctional.capWeight P G lam L) atTop
      (𝓝 (criticalCapWeight P G L)) := by
  unfold NonsimpleFunctional.capWeight criticalCapWeight
  exact (tendsto_finsetSum Finset.univ (fun j _ =>
    (boundaryFactor_tendsto_critical (max (L j) 0)).mul
      (tendsto_finsetProd (Finset.univ.erase j) (fun i _ =>
        cap_tendsto_critical P G (max (L i) 0) (le_max_right _ _))))).mul tendsto_const_nhds

lemma criticalCapWeight_measurable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (k : ℕ) : Measurable (criticalCapWeight P G : (Fin k→ℝ)→ℝ) := by
  have hb : Continuous (fun t : ℝ=>boundaryFactor y₀ t) := by
    simpa only [Function.comp_def,id] using boundaryFactor_joint_continuous.comp
      ((continuous_const : Continuous (fun _ : ℝ=>(⟨y₀,⟨y₀_pos.le,le_rfl⟩⟩ : Icc (0 : ℝ) y₀))).prodMk continuous_id)
  have hbi (i : Fin k) : Measurable (fun L : Fin k→ℝ=>boundaryFactor y₀ (max (L i) 0)) :=
    hb.measurable.comp ((measurable_pi_apply i).max measurable_const)
  have hci (i : Fin k) : Measurable (fun L : Fin k→ℝ=>
      (planarCapSeries P G (max (L i) 0) xCritical).re) :=
    (cap_closed_clipped_measurable P G xCritical
      ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩).comp (measurable_pi_apply i)
  unfold criticalCapWeight
  exact (Finset.measurable_fun_sum _ (fun j _=>(hbi j).mul
    (Finset.measurable_fun_prod _ (fun i _=>hci i)))).mul
      (Finset.measurable_fun_prod _ (fun i _=>measurable_pi_apply i))

/-- The critical bound is proved from the actual density limit and the
already proved uniform positive-density cap bound, with the same produced C. -/
lemma criticalCapWeight_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (k : ℕ) (R : ℝ) :
    ∃C : ℝ,0<C ∧ ∀L∈Icc (fun _ : Fin k=>(0 : ℝ)) (fun _=>R),
      |criticalCapWeight P G L|≤C := by
  obtain ⟨C,hC,hb⟩:=NonsimpleFunctional.capWeight_box_bound P G k R
  refine ⟨C,hC,?_⟩
  intro L hL
  exact le_of_tendsto ((capWeight_tendsto_critical P G L).abs)
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam;exact hb lam hlam L hL)

end WP.V5.Stage1.OrbitalEndpoint
