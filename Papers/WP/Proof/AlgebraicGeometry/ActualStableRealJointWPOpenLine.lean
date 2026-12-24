import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenComplete

/-! The constant-rank straightening forces a vanishing derivative along the complement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Module Set Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem inverse_kills_complement {f b : E → E} {z : E} {B A : E →L[ℝ] E}
    {W : Submodule ℝ E} (hW : IsCompl (LinearMap.range B.toLinearMap) W)
    (hA : ∀ u, A u ∈ W) (hb : DifferentiableAt ℝ b z)
    (hf : DifferentiableAt ℝ f (b z))
    (hr : finrank ℝ (LinearMap.range (fderiv ℝ f (b z)).toLinearMap) ≤
      finrank ℝ (LinearMap.range B.toLinearMap))
    (he : ∀ᶠ t in 𝓝 z, f (b t) + A (b t) = t) (v : E) (hv : v ∈ W) :
    fderiv ℝ (f ∘ b) z v = 0 := by
  let L := fderiv ℝ f (b z)
  let K := fderiv ℝ b z
  have hi : HasFDerivAt id ((L + A).comp K) z :=
    ((hf.hasFDerivAt.add A.hasFDerivAt).comp z hb.hasFDerivAt).congr_of_eventuallyEq
      (he.mono fun _ h => h.symm)
  have hi' (w : E) : (L + A) (K w) = w :=
    DFunLike.congr_fun (hi.unique (hasFDerivAt_id z)) w
  have hd := complementary_range hW L A hA hr fun w => ⟨K w,hi' w⟩
  rw [fderiv_comp z hf hb,ContinuousLinearMap.comp_apply]
  apply Submodule.disjoint_def.mp hd _ (LinearMap.mem_range_self _ (K v))
  have eq : L (K v) = v - A (K v) := eq_sub_of_add_eq (hi' v)
  exact eq.symm ▸ W.sub_mem hv (hA (K v))

omit [FiniteDimensional ℝ E] in
theorem flat_line {q : E → E} {z v : E}
    (hq : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ q y ∧ fderiv ℝ q y v = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, q (z + t • v) = q z := by
  let g (t : ℝ) := z + t • v
  have hg : Tendsto g (𝓝 0) (𝓝 z) := by
    have h : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [g,zero_smul,add_zero] using (h.tendsto 0)
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (q ∘ g) 0 t := by
    filter_upwards [hg.eventually hq] with t ht
    have h : HasDerivAt g v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add z)
    exact ht.2 ▸ ht.1.hasFDerivAt.comp_hasDerivAt t h
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hd
  filter_upwards [ball_mem_nhds (0 : ℝ) hr] with t ht
  have he : (q ∘ g) t = (q ∘ g) 0 :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) r).isPreconnected
      (fun _ h => (hr' h).differentiableAt.differentiableWithinAt)
      (fun _ h => (hr' h).deriv) ht (mem_ball_self hr)
  simpa only [Function.comp_apply,g,zero_smul,add_zero] using he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface
