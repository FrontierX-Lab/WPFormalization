import Papers.WP.Proof.Spectral.Huang.ActualDomination.SourceEigenBridge

/-! Finite actual eigenspace expansions transferred to the chosen source representatives. -/

noncomputable section
set_option autoImplicit false
universe u

namespace WP.V5.Spectral.ActualDomination
open Set MeasureTheory WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel WP.V5.Spectral.SourceEigenfunctionRealization
open scoped UpperHalfPlane MatrixGroups

variable (S : QuotientSurface.{u}) (hc : S.domain = univ) (h : DeckRegularity S)
  (l : SL2Lift (Deck (sourceGroup S h))) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hΓ : QuotientGeometrySpecification (sourceGroup S h)) (ha : SourceAreaCompatibility S hc h hΓ)

theorem source_eigenfunction_expansion {ell : ℝ} (φ : S.Point → ℂ)
    (hφ : HyperbolicL2Eigenfunction S φ ell) (x : ActualPDE.L2Space l.group)
    (hx : sourceL2Map S hc h l hΓ ha x = hφ.1.toLp φ)
    (u : ℕ → ActualPDE.L2Space l.group) (v : ℕ → S.Point → ℂ) (c : ℕ →₀ ℂ)
    (hsum : ∑ j ∈ c.support, c j • u j = x)
    (hae : ∀ j ∈ c.support, (sourceL2Map S hc h l hΓ ha (u j) : S.Point → ℂ) =ᵐ[S.area] v j) :
    φ =ᵐ[S.area] fun p => ∑ j ∈ c.support, c j * v j p := by
  let M := sourceL2Map S hc h l hΓ ha
  have hsmul : ∀ᵐ p ∂S.area, ∀ j ∈ c.support,
      (c j • M (u j) : Lp ℂ 2 S.area) p = c j * v j p := by
    apply ae_all_iff.mpr
    intro j
    apply ae_all_iff.mpr
    intro hj
    filter_upwards [Lp.coeFn_smul (c j) (M (u j)), hae j hj] with p hp hq
    rw [hp, Pi.smul_apply, smul_eq_mul]
    exact congrArg (c j * ·) hq
  have he : (∑ j ∈ c.support, c j • M (u j)) = hφ.1.toLp φ := by
    rw [← hx, ← hsum, map_sum]
    simp only [M, map_smul]
  refine hφ.1.coeFn_toLp.symm.trans ?_
  rw [← he]
  refine (Lp.coeFn_fun_finsetSum c.support (fun j => c j • M (u j))).trans ?_
  filter_upwards [hsmul] with p hp
  exact Finset.sum_congr rfl hp

end WP.V5.Spectral.ActualDomination
