import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.AnalyticMovingCyclicTrace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalSignedPoleMatching
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalPoleParameter

/-! The two moving physical row families contract against the actual
reduced band and pole band, in the same physical output basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set InnerProductSpace ContinuousLinearMap
open scoped ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.ModelZeta

set_option maxHeartbeats 1100000 in
-- The two row contractions and operator diagonals share the same basis and spectral subtype.
/-- The reduced and residue traces simultaneously read the actual
operator diagonals, including the two-point difference off the pole. -/
theorem exists_physical_moving_end_band_readouts
    {T E H I : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis I ℂ H) (K L : T → ℂ → E →L[ℂ] H)
    (hK : ∀ t, AnalyticOnNhd ℂ (K t) (rightHalfPlane (1 / 2)))
    (hL : ∀ t, AnalyticOnNhd ℂ (L t) (rightHalfPlane (1 / 2)))
    (u v : T × RightSpectralParameter → lp (fun _ : I => E) 2)
    (hu : Continuous u) (hv : Continuous v)
    (hU : ∀ p i, u p i = (K p.1 p.2.val).adjoint (e i))
    (hV : ∀ p i, v p i = (L p.1 (conj p.2.val)).adjoint (e i))
    (M N : T → ℂ → E →L[ℂ] E)
    (hM : ∀ t, AnalyticOnNhd ℂ (M t) (rightHalfPlane (1 / 2)))
    (hN : ∀ t, AnalyticOnNhd ℂ (N t) (rightHalfPlane (1 / 2)))
    (hMW : ∀ a b : E, Continuous
      (fun p : T × RightSpectralParameter => inner ℂ a (M p.1 p.2.val b)))
    (hNW : ∀ a b : E, Continuous
      (fun p : T × RightSpectralParameter => inner ℂ a (N p.1 p.2.val b)))
    (hMB : ∀ z₀ ∈ rightHalfPlane (1 / 2), ∃ O : Set ℂ, IsOpen O ∧ z₀ ∈ O ∧
      O ⊆ rightHalfPlane (1 / 2) ∧ ∃ C ≥ (0 : ℝ), ∀ t, ∀ z ∈ O, ‖M t z‖ ≤ C)
    (hNB : ∀ z₀ ∈ rightHalfPlane (1 / 2), ∃ O : Set ℂ, IsOpen O ∧ z₀ ∈ O ∧
      O ⊆ rightHalfPlane (1 / 2) ∧ ∃ C ≥ (0 : ℝ), ∀ t, ∀ z ∈ O, ‖N t z‖ ≤ C) :
    ∃ A B : T → ℂ → ℂ,
      (∀ t, AnalyticOnNhd ℂ (A t) (rightHalfPlane (1 / 2))) ∧
      (∀ t, AnalyticOnNhd ℂ (B t) (rightHalfPlane (1 / 2))) ∧
      ContinuousOn (fun p : T × ℂ => A p.1 p.2) (univ ×ˢ rightHalfPlane (1 / 2)) ∧
      ContinuousOn (fun p : T × ℂ => B p.1 p.2) (univ ×ˢ rightHalfPlane (1 / 2)) ∧
      ∀ (t : T) (z : RightSpectralParameter),
        HasSum (fun i => inner ℂ (e i) (K t z.val (M t z.val ((L t (conj z.val)).adjoint (e i)))))
          (A t z.val) ∧
        HasSum (fun i => inner ℂ (e i) (K t z.val (N t z.val ((L t (conj z.val)).adjoint (e i)))))
          (B t z.val) := by
  obtain ⟨A,hAa,hAc,hAr⟩ := exists_analytic_moving_cyclic_trace e K L hK hL
    u v hu hv hU hV M hM hMW hMB
  obtain ⟨B,hBa,hBc,hBr⟩ := exists_analytic_moving_cyclic_trace e K L hK hL
    u v hu hv hU hV N hN hNW hNB
  refine ⟨A,B,hAa,hBa,hAc.mono (fun _ h => h.2),hBc.mono (fun _ h => h.2),?_⟩
  intro t z
  let p : T × RightSpectralParameter := (t,z)
  have hAM := contracted_rows_trace_hasSum e (K t z.val) (L t (conj z.val)) (M t z.val)
    (u p) (v p) (hU p) (hV p)
  have hBN := contracted_rows_trace_hasSum e (K t z.val) (L t (conj z.val)) (N t z.val)
    (u p) (v p) (hU p) (hV p)
  exact ⟨(hAr p).symm ▸ hAM,(hBr p).symm ▸ hBN⟩

/-- Adding an actual scalar residue uses exactly the same basis series
as the separate reduced and pole contractions. -/
theorem physical_end_band_full_diagonal_readout {E H I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis I ℂ H) (K L : E →L[ℂ] H) (M N : E →L[ℂ] E) (δ A B : ℂ)
    (hA : HasSum (fun i => inner ℂ (e i) (K (M (L.adjoint (e i))))) A)
    (hB : HasSum (fun i => inner ℂ (e i) (K (N (L.adjoint (e i))))) B) :
    HasSum (fun i => inner ℂ (e i) (K ((M + δ • N) (L.adjoint (e i))))) (A + δ * B) := by
  simpa only [add_apply, smul_apply, map_add, map_smul, inner_add_right, inner_smul_right] using
    hA.add (hB.mul_left δ)

end WP.V5.Spectral.SchulzeExact
