import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleOverlap

/-! Density comparison uses only the vertical Möbius relation on the developing atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville

open ComplexEtale Relative

variable {d : ℕ} {ι : Type} [Fintype ι] {x : Model d}
    {K : Relative.Cover ι (Hermitian.J d) x}
    {φ ψ : ι → Model d × ℂ → ℝ} {a b : ι → Model d × ℂ → ℂ}

theorem developed_change
    (h : ∀ i z, locus K i z → Charts (φ i) (a i) (x, z))
    (he : ∀ i j z, z ∈ (K.change i j).coord.source →
      Overlap (K.change i j).F (a i) (a j) (x, z))
    (i j : ι) (z : ℂ) (hz : z ∈ (K.change i j).coord.source) :
    ∀ᶠ p in 𝓝 (x, z), Real.exp (φ i p) = Real.exp (φ j ((K.change i j).F p)) *
      Complex.normSq (deriv (fibreMap (Prod.snd ∘ (K.change i j).F) p) p.2) := by
  have hi := h i z (Or.inr ⟨j, Or.inl hz⟩)
  have hj := h j _ (Or.inr ⟨i, Or.inr ((K.change i j).coord.map_source hz)⟩)
  rw [← (K.change i j).fibre _ hz] at hj
  obtain ⟨_, _, ho⟩ := he i j z hz
  have ht := ((K.change i j).smooth _ hz).self_of_nhds.continuousAt.tendsto
  filter_upwards [hi, ht.eventually hj, ho] with p hp hq hpq
  obtain ⟨P, hP, hc⟩ := hpq
  rw [hP.deriv]
  exact metric_covariance P hp.2 hq.2 hP hc

theorem developed_ratio
    (h : ∀ i z, locus K i z → Charts (φ i) (a i) (x, z))
    (he : ∀ i j z, z ∈ (K.change i j).coord.source →
      Overlap (K.change i j).F (a i) (a j) (x, z))
    (h' : ∀ i z, locus K i z → Charts (ψ i) (b i) (x, z))
    (he' : ∀ i j z, z ∈ (K.change i j).coord.source →
      Overlap (K.change i j).F (b i) (b j) (x, z))
    (i j : ι) (z : ℂ) (hz : z ∈ (K.change i j).coord.source) :
    ∀ᶠ p in 𝓝 (x, z), φ i p - ψ i p = φ j ((K.change i j).F p) - ψ j ((K.change i j).F p) := by
  filter_upwards [developed_change h he i j z hz, developed_change h' he' i j z hz]
    with p hp hq
  apply Real.exp_injective
  rw [Real.exp_sub, Real.exp_sub, div_eq_div_iff (Real.exp_ne_zero _) (Real.exp_ne_zero _),
    hp, hq]
  ring

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
