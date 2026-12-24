import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.Measurable

/-! The L.1 probability bound gives one actual measurable negligible event
along arbitrary diverging genus/cusp sequences. The event retains ALL ranks,
genera, cusp labels and original intrinsic side areas. No planar lower density
or fixed topology is imposed. This supplies no caller gap by itself. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.CommonBoundary
open WP WP.External WP.Critical WP.V5.CompetingCuts
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

include AC Cuts in
theorem original_common_boundary_probability_tendsto_zero
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (M : ℝ) (hM : 0 < M) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hng : ∀ᶠ m in atTop, (ns m : ℝ) ≤ M * (gs m : ℝ))
    (u : ℕ → ℝ) (hu : ∀ᶠ m in atTop, 0 < u m)
    (hulim : Tendsto u atTop (𝓝 0)) :
    (∀ m, MeasurableSet (actualTwoSideCompetingEvent A T (gs m) (ns m) (u m))) ∧
      Tendsto (fun m => wpProbability G (gs m) (ns m)
        (actualTwoSideCompetingEvent A T (gs m) (ns m) (u m))) atTop (𝓝 0) := by
  refine ⟨fun m => actual_common_boundary_event_measurable T A AC Cuts MI _ _ _, ?_⟩
  obtain ⟨u0, C, hu0, hC, g0, n0, _hg0, _hn0, hbound⟩ :=
    original_actual_twoSide_competing_cuts A T MI RG M hM
  have hpoly : Tendsto (fun m => C * ((u m) ^ 4 + (u m) ^ 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul ((hulim.pow 4).add (hulim.pow 2)))
  have hupper : Tendsto (fun m => ENNReal.ofReal (C * ((u m) ^ 4 + (u m) ^ 2)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpoly
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (fun _ => zero_le))
  filter_upwards [hg.eventually_ge_atTop (max g0 1), hn.eventually_ge_atTop n0,
    hng, hu, hulim.eventually (gt_mem_nhds hu0)] with m hgm hnm hngm hum hum0
  have hg1 : 1 ≤ gs m := (le_max_right _ _).trans hgm
  have hgR : (1 : ℝ) ≤ gs m := by exact_mod_cast hg1
  have hpos : 0 < (gs m : ℝ) := by linarith
  have hdiv : (u m) ^ 2 / (gs m : ℝ) ≤ (u m) ^ 2 := by
    apply (div_le_iff₀ hpos).mpr
    exact le_mul_of_one_le_right (sq_nonneg _) hgR
  exact (hbound (gs m) (ns m) ((le_max_left _ _).trans hgm) hnm hngm
    (u m) ⟨hum, hum0.le⟩).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) hC.le))

/-- The same ONE event excludes every actual intrinsic two-side witness,
before any choice of cut rank, physical primitive tuple, or cut realization. -/
theorem outside_actual_common_boundary_event
    {g n : ℕ} {u : ℝ} {X : G.Moduli g n (fun _ => 0)}
    (hX : X ∉ actualTwoSideCompetingEvent A T g n u)
    {r : ℕ} (hr : 0 < r) (o : TwoSideOrbit T g n r)
    (hnot : ¬(r = 1 ∧ (twoSideAllocation T hr o).1.val = 0))
    (f : Fin r → H.Primitive g n X) (hf : T.orbitMem o.val X f)
    (C : CutComponentRealization A T o.val X f hf) :
    u < (∑ e, H.length (f e)) /
      min (((C.piece ((orderedOrbitRealization T hr o).vertices.symm 0)).model.surface.area univ).toReal)
        (((C.piece ((orderedOrbitRealization T hr o).vertices.symm 1)).model.surface.area univ).toReal) := by
  apply lt_of_not_ge
  intro hratio
  exact hX ⟨r, hr, o, hnot, f, hf, C, hratio⟩

end WP.V5.CommonBoundary
