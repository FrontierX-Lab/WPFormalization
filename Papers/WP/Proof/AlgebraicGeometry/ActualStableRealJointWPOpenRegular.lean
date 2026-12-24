import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenLine

/-! A continuously differentiable map with isolated fibres has full rank on a dense set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Module Set Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def differential_rank (f : E → E) (x : E) :=
  finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap)

theorem regular_at_peak (f : E → E) (x : E)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y ∧ differential_rank f y ≤ differential_rank f x)
    (hi : ∀ᶠ y in 𝓝[≠] x, f y ≠ f x) : (fderiv ℝ f x).det ≠ 0 := by
  intro h
  obtain ⟨W,A,v,hW,ha,hd,hv,hn⟩ := complete_singular _ h
  let g := f + ⇑A
  have h₀ := hf.self_of_nhds.1
  have hg : ContDiffAt ℝ 1 g x := h₀.add A.contDiff.contDiffAt
  let L := fderiv ℝ f x + A
  let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap hd).toContinuousLinearEquiv
  have he : HasFDerivAt g e.toContinuousLinearMap x :=
    (h₀.differentiableAt one_ne_zero).hasFDerivAt.add A.hasFDerivAt
  let b := hg.localInverse he one_ne_zero
  have hb : ContDiffAt ℝ 1 b (g x) := hg.to_localInverse he one_ne_zero
  have hs := hg.hasStrictFDerivAt' he one_ne_zero
  have hbx : b (g x) = x := hs.eventually_left_inverse.self_of_nhds
  have hr : ∀ᶠ t in 𝓝 (g x), g (b t) = t := hs.eventually_right_inverse
  have ht : Tendsto b (𝓝 (g x)) (𝓝 x) := by
    simpa only [hbx] using hb.continuousAt.tendsto
  have hq : ∀ᶠ t in 𝓝 (g x),
      DifferentiableAt ℝ (f ∘ b) t ∧ fderiv ℝ (f ∘ b) t v = 0 := by
    filter_upwards [hb.eventually (by simp),ht.eventually hf,hr.eventually_nhds]
      with t ht' hu he'
    have h₁ := ht'.differentiableAt one_ne_zero
    have h₂ := hu.1.differentiableAt one_ne_zero
    exact ⟨h₂.comp t h₁,inverse_kills_complement hW ha h₁ h₂ hu.2 he' v hv⟩
  have hu : Tendsto (fun t : ℝ => g x + t • v) (𝓝 0) (𝓝 (g x)) := by
    have hc : Continuous (fun t : ℝ => g x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using hc.tendsto 0
  have hy : ∀ᶠ t : ℝ in 𝓝 0, t = 0 := by
    filter_upwards [flat_line hq,hu.eventually hr,(ht.comp hu).eventually
      (eventually_nhdsWithin_iff.mp hi)] with t h₁ h₂ h₃
    have h₄ : b (g x + t • v) = x := by
      by_contra hne
      exact h₃ hne (h₁.trans (congrArg f hbx))
    rw [h₄] at h₂
    exact (smul_eq_zero.mp (add_left_cancel (h₂.symm.trans (add_zero (g x)).symm))).resolve_right hn
  obtain ⟨t,heq,hne⟩ := ((hy.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ))).exists
  exact hne heq

theorem full_rank {r : ℕ} (f : (Fin r → ℝ) → (Fin r → ℝ)) (x : Fin r → ℝ)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y ∧ ∀ᶠ z in 𝓝[≠] y, f z ≠ f y) :
    ∃ᶠ y in 𝓝 x, (fderiv ℝ f y).det ≠ 0 := by
  classical
  intro he
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp (hf.and he)
  let R := differential_rank f
  have hfin : (R '' U).Finite :=
    (Set.finite_Iic (finrank ℝ (Fin r → ℝ))).subset (by
      rintro _ ⟨y,_,rfl⟩
      exact Submodule.finrank_le _)
  obtain ⟨k,hk,hh⟩ := hfin.toFinset.exists_max_image id
    ⟨R x,hfin.mem_toFinset.mpr ⟨x,hx,rfl⟩⟩
  obtain ⟨p,hp,hpk⟩ := hfin.mem_toFinset.mp hk
  refine (hU hp).2 (regular_at_peak f p ?_ (hU hp).1.2)
  filter_upwards [ho.eventually_mem hp] with y hy
  exact ⟨(hU hy).1.1,(hh _ (hfin.mem_toFinset.mpr ⟨y,hy,rfl⟩)).trans_eq hpk.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface
