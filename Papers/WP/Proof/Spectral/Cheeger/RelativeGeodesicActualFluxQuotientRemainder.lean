import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFluxWeightRemainder

/-! The actual compactly supported derivative-of-weight term lives on
the original quotient surface. Its finite sum cancels there. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Filter Function MeasureTheory Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- The derivative-of-weight term is a continuous actual quotient
observable. Its support is contained in the original motion support. -/
theorem CompactCutIsotopy.exists_actual_quotient_flux_remainder
    (A : CompactCutIsotopy Γ C) (L : C(ℝ × (ℝ × ℝ),ℍ))
    (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hDeck : ∀ (a : Γ) t z, L (t,originalLogHeightChart (a • z)) =
      a • L (t,originalLogHeightChart z))
    (hFix : ∀ z : ℍ, (∀ t, A.map t (OrbitSurface.projection Γ z) = OrbitSurface.projection Γ z) →
      ∀ t, L (t,originalLogHeightChart z) = z)
    (K : Set (OrbitSurface Γ)) (hK : IsClosed K)
    (hOutside : ∀ t z, z ∉ K → A.map t z = z)
    (w : OrbitSurface Γ → ℝ)
    (hW : ContDiff ℝ 1 (w ∘ OrbitSurface.projection Γ ∘ originalLogHeightChart.symm)) :
    let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
    let x (z : ℝ × (ℝ × ℝ)) := (L z).re
    let y (z : ℝ × (ℝ × ℝ)) := (L z).im
    ∃ R : OrbitSurface Γ → ℝ, Continuous R ∧ tsupport R ⊆ K ∧
      ∀ p, R (φ p) = originalFluxWeightRemainder (w ∘ φ) x y p := by
  let π := OrbitSurface.projection Γ
  let Q := originalLogHeightChart.symm
  let φ := π ∘ Q
  let W := w ∘ φ
  let x (z : ℝ × (ℝ × ℝ)) := (L z).re
  let y (z : ℝ × (ℝ × ℝ)) := (L z).im
  let F := originalFluxWeightRemainder W x y
  have hx : ContDiff ℝ 2 x := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
  have hy : ContDiff ℝ 2 y := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
  have hFC : Continuous F := continuous_originalFluxWeightRemainder W hW x y hx hy
    (fun p => (L p).im_ne_zero)
  have hφ : Continuous φ := (OrbitSurface.continuous_projection Γ).comp Q.continuous
  have hφO : IsOpenMap φ := (OrbitSurface.projection_isCoveringMap Γ).isOpenMap.comp Q.isOpenMap
  have hφS : Surjective φ := (OrbitSurface.projection_surjective Γ).comp Q.surjective
  classical
  have hChoice (z : OrbitSurface Γ) := hφS z
  choose q hq using hChoice
  let R := F ∘ q
  have hEq (p : ℝ × ℝ) : R (φ p) = F p := by
    let p' := q (φ p)
    have hP : π (Q p) = π (Q p') := (hq (φ p)).symm
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ (Q p) (Q p')).mp hP
    let M := originalLogHeightFrame (a : SL(2, ℝ))
    have hMP : M p = p' := by
      change originalLogHeightChart ((a : SL(2, ℝ)) • Q p) = p'
      rw [show (a : SL(2, ℝ)) • Q p = Q p' from ha,originalLogHeightChart.apply_symm_apply]
    have hInv (r : ℝ × ℝ) : W (M r) = W r := by
      change w (π (Q (originalLogHeightChart ((a : SL(2, ℝ)) • Q r)))) = w (π (Q r))
      rw [originalLogHeightChart.symm_apply_apply]
      exact congrArg w (OrbitSurface.projection_smul Γ a (Q r))
    have h := originalFluxWeightRemainder_actual_deck_invariant L hL hDeck W
      (hW.differentiable one_ne_zero) a hInv p
    change F (M p) = F p at h
    rw [hMP] at h
    exact h
  have hRC : Continuous R := (hφO.isQuotientMap hφ hφS).continuous_iff.mpr
    (by rw [show R ∘ φ = F from funext hEq]; exact hFC)
  have hRS : tsupport R ⊆ K := by
    apply closure_minimal _ hK
    intro z hz
    by_contra hn
    obtain ⟨p,hp⟩ := hφS z
    have hL0 (t : ℝ) : L (t,p) = Q p := by
      have h' := hFix (Q p) (fun t => hOutside t (φ p) (fun h => hn (hp ▸ h)))
      have ht := h' t
      rw [originalLogHeightChart.apply_symm_apply] at ht
      exact ht
    have hVan (v : ℝ × ℝ) : integratedPoincareFlux x y v p = 0 :=
      integrated_poincare_flux_eq_zero_of_stationary x y (hx.differentiable (by norm_num))
        (hy.differentiable (by norm_num)) p v
        (fun t => congrArg UpperHalfPlane.re ((hL0 t).trans (hL0 0).symm))
        (fun t => congrArg UpperHalfPlane.im ((hL0 t).trans (hL0 0).symm))
    have h0 : F p = 0 := by
      change originalFluxWeightRemainder W x y p = 0
      simp only [originalFluxWeightRemainder,hVan,mul_zero,sub_self,zero_div]
    exact hz (hp ▸ (hEq p).trans h0)
  exact ⟨R,hRC,hRS,hEq⟩

/-- When the actual original chart weights sum to one around the
motion support, their actual quotient remainder observables sum to zero. -/
theorem actual_quotient_flux_remainders_cancel
    {ι : Type*} [Fintype ι] (w R : ι → OrbitSurface Γ → ℝ)
    (K O : Set (OrbitSurface Γ)) (hO : IsOpen O) (hKO : K ⊆ O)
    (hUnity : ∀ z ∈ O, ∑ i : ι, w i z = 1)
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hOutside : ∀ p : ℝ × ℝ, OrbitSurface.projection Γ (originalLogHeightChart.symm p) ∉ K →
      ∀ t, x (t,p) = x (0,p) ∧ y (t,p) = y (0,p))
    (hW : ∀ i, Differentiable ℝ (w i ∘ OrbitSurface.projection Γ ∘ originalLogHeightChart.symm))
    (hR : ∀ i p, R i (OrbitSurface.projection Γ (originalLogHeightChart.symm p)) =
      originalFluxWeightRemainder (w i ∘ OrbitSurface.projection Γ ∘ originalLogHeightChart.symm) x y p)
    (z : OrbitSurface Γ) : ∑ i : ι, R i z = 0 := by
  let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
  obtain ⟨p,rfl⟩ := (OrbitSurface.projection_surjective Γ).comp originalLogHeightChart.symm.surjective z
  have hφ : Continuous φ :=
    (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  change (∑ i : ι, R i (OrbitSurface.projection Γ (originalLogHeightChart.symm p))) = 0
  simp_rw [hR]
  apply originalFluxWeightRemainder_finite_sum_zero _ x y hx hy (φ ⁻¹' K) hW _ hOutside
  intro p hp
  filter_upwards [(hO.preimage hφ).mem_nhds (hKO hp)] with q hq
  exact hUnity (φ q) hq

end WP.Spectral.RelativeGeodesic
