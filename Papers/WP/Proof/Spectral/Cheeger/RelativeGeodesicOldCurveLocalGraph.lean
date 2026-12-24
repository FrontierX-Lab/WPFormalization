import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothFermiGerm

/-! An immersed original old edge gives a genuine local graph in an
ordinary physical complex coordinate sheet. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter _root_.Topology

/-- A smooth immersed real curve in the complex plane is a graph over
one of the two actual real coordinates on a neighborhood. -/
theorem immersed_complex_curve_smooth_graph
    (p : ℝ → ℂ) (t : ℝ)
    (hSmooth : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ (⊤ : ℕ∞) p s)
    (hImmersed : deriv p t ≠ 0) :
    ∃ (C : ℂ ≃L[ℝ] (ℝ × ℝ)) (g inv : ℝ → ℝ),
      let d (s : ℝ) := (C (p s)).1
      let v (s : ℝ) := (C (p s)).2
      ContDiff ℝ (⊤ : ℕ∞) g ∧ ContinuousAt inv (d t) ∧ inv (d t) = t ∧
      (∀ᶠ s in 𝓝 t, v s = g (d s)) ∧
      ∀ᶠ u in 𝓝 (d t), d (inv u) = u ∧ v (inv u) = g u := by
  have hDir : ∃ C : ℂ ≃L[ℝ] (ℝ × ℝ), (C (deriv p t)).1 ≠ 0 := by
    by_cases hr : (deriv p t).re = 0
    · have hi : (deriv p t).im ≠ 0 := by
        intro h
        apply hImmersed
        exact Complex.ext hr h
      exact ⟨Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ), hi⟩
    · exact ⟨Complex.equivRealProdCLM, hr⟩
  obtain ⟨C, hC⟩ := hDir
  let d (s : ℝ) := (C (p s)).1
  let v (s : ℝ) := (C (p s)).2
  let L := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp C.toContinuousLinearMap
  have hd (s : ℝ) (hs : ContDiffAt ℝ (⊤ : ℕ∞) p s) : ContDiffAt ℝ (⊤ : ℕ∞) d s :=
    L.contDiff.contDiffAt.comp s hs
  have hv (s : ℝ) (hs : ContDiffAt ℝ (⊤ : ℕ∞) p s) : ContDiffAt ℝ (⊤ : ℕ∞) v s :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp C.toContinuousLinearMap).contDiff.contDiffAt.comp s hs
  have hDeriv : deriv d t ≠ 0 := by
    have hAt : HasDerivAt d ((C (deriv p t)).1) t :=
      L.hasFDerivAt.comp_hasDerivAt t (hSmooth.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    rwa [hAt.deriv]
  obtain ⟨inv, hInvT, hLeft, hRight⟩ :=
    exists_smooth_local_inverse_neighborhood (hSmooth.mono hd) hDeriv
  have hInv : ContinuousAt inv (d t) := hRight.self_of_nhds.2.continuousAt
  have hApproach : Tendsto inv (𝓝 (d t)) (𝓝 t) := by
    simpa only [hInvT] using (show Tendsto inv (𝓝 (d t)) (𝓝 (inv (d t))) from hInv)
  have hLocal : ∀ᶠ u in 𝓝 (d t), ContDiffAt ℝ (⊤ : ℕ∞) (v ∘ inv) u := by
    filter_upwards [hRight, hApproach.eventually hSmooth] with u hu hp
    exact (hv (inv u) hp).comp u hu.2
  obtain ⟨g, hg, hEq⟩ := exists_global_smooth_real_germ hLocal
  refine ⟨C, g, inv, hg, hInv, hInvT, ?_, ?_⟩
  · filter_upwards [hLeft, (hd t hSmooth.self_of_nhds).continuousAt.eventually hEq] with s hs he
    simpa only [Function.comp_apply, hs] using he
  · filter_upwards [hRight, hEq] with u hu he
    exact ⟨hu.1, he⟩

end WP.Spectral.RelativeGeodesic
