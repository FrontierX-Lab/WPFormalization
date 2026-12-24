import Papers.WP.Proof.Spectral.CriticalMatching.SupportBudget.CuspHeight
import Papers.WP.Proof.Spectral.CriticalMatching.SupportBudget.MovingCoreAnchor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SupportBudget
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Local
open WP.V5.Spectral.FunnelPingPongProof
open scoped UpperHalfPlane MatrixGroups

/-- A bound in ALL actual parabolic frames is invariant under changing the
lift of the SAME quotient point. The parabolic and its frame are conjugated
by the ACTUAL deck element, not relabelled arbitrarily. -/
theorem all_parabolic_height_bound_projection_invariant
    (Γ : Subgroup SL(2,ℝ)) (z₀ z₁ : ℍ)
    (he : OrbitSurface.projection Γ z₀=OrbitSurface.projection Γ z₁) (T : ℝ)
    (hT : ∀ γ : Γ,γ≠1 → ∀ (P : SL(2,ℝ)) (q : ℝ),q≠0 →
      (inFrame P γ=unipotent q ∨ inFrame P γ=-unipotent q) →
        Real.log ((P⁻¹ • z₀).im/|q|)≤T) :
    ∀ γ : Γ,γ≠1 → ∀ (P : SL(2,ℝ)) (q : ℝ),q≠0 →
      (inFrame P γ=unipotent q ∨ inFrame P γ=-unipotent q) →
        Real.log ((P⁻¹ • z₁).im/|q|)≤T := by
  obtain ⟨η,hη⟩ := (OrbitSurface.projection_eq_iff Γ z₀ z₁).mp he
  intro γ hγ P q hq hf
  let γ' : Γ := η⁻¹*γ*η
  let P' : SL(2,ℝ) := (η:SL(2,ℝ))⁻¹*P
  have hγ' : γ'≠1 := by
    intro hh
    have h := congrArg (fun δ : Γ => η*δ*η⁻¹) hh
    apply hγ
    simpa [γ',mul_assoc] using h
  have hframe : inFrame P' γ'=inFrame P γ := by
    simp only [P',γ',inFrame,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv]
    group
  have hf' : inFrame P' γ'=unipotent q ∨ inFrame P' γ'=-unipotent q := by rw [hframe];exact hf
  have hh := hT γ' hγ' P' q hq hf'
  have hheight : P'⁻¹ • z₀=P⁻¹ • z₁ := by
    simp only [P',mul_inv_rev,inv_inv,mul_smul]
    change P⁻¹ • (η • z₀)=P⁻¹ • z₁
    rw [hη]
  rw [hheight] at hh
  exact hh

/-- ONE actual geometric support budget on a compact moving model carrier:
its literal projected Nielsen-core distance and ALL normalized signed cusp
heights are bounded, for EVERY lift of each quotient point. All bounds are
proved from compactness, a real core anchor and the explicit concrete-group
based displacement. No desired support bound is an input. -/
theorem compact_moving_projected_support_budget
    {J : Set ℝ} (hJ : IsCompact J) (a : ℝ) (ha : 2<a) (w : ℝ → ℝ)
    (hw : ∀ s∈J,a≤w s)
    [∀ s : J,DiscreteTopology (sourceHom (w s.val)).range]
    [∀ s : J,IsCancelSMul (sourceHom (w s.val)).range ℍ]
    (K : Set ℍ) (hK : IsCompact K) (z₀ : ℍ) (φ : ℝ → ℍ → ℍ)
    (hφ : ContinuousOn (fun p : ℝ × ℍ => φ p.1 p.2) (J ×ˢ (K ∪ {z₀})))
    (hcore : ∀ s : J,φ s.val z₀∈CoreCover.coreDomain (sourcePSLHom (w s.val)).range) :
    ∃ T : ℝ,0<T ∧ ∀ s : J,
      ∀ p∈OrbitSurface.projection (sourceHom (w s.val)).range '' (φ s.val '' K),
        infDist p (OrbitSurface.projection (sourceHom (w s.val)).range ''
          CoreCover.coreDomain (sourcePSLHom (w s.val)).range)≤T ∧
        ∀ z : ℍ,OrbitSurface.projection (sourceHom (w s.val)).range z=p →
          ∀ γ : (sourceHom (w s.val)).range,γ≠1 →
            ∀ (P : SL(2,ℝ)) (q : ℝ),q≠0 →
              (inFrame P γ=unipotent q ∨ inFrame P γ=-unipotent q) →
                Real.log ((P⁻¹ • z).im/|q|)≤T := by
  obtain ⟨c,hc,hcusp⟩ := uniform_source_normalized_cusp_height a ha
  obtain ⟨R,hR,hbound⟩ := compact_moving_core_anchor_bound hJ w K hK z₀ φ hφ hcore
  let T := max R (R-Real.log (2*Real.sinh (c/2)))
  refine ⟨T,hR.trans_le (le_max_left _ _),?_⟩
  intro s p hp
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hp
  refine ⟨((hbound s x hx).2).trans (le_max_left _ _),?_⟩
  intro z hz
  apply all_parabolic_height_bound_projection_invariant (sourceHom (w s.val)).range
    (φ s.val x) z hz.symm T
  intro γ hγ P q hq hf
  exact (hcusp (w s.val) (hw s.val s.property) γ hγ P q hq hf (φ s.val x) R
    (hbound s x hx).1).trans (le_max_right _ _)

/-- The physical positive-waist parameter really stays above its concrete
ping-pong threshold. This is a scalar fact, not a spectral/model premise. -/
theorem physical_parameter_mono {d s : ℝ} (hd : 0 < d) (hs : d ≤ s) :
    2*Real.cosh (d/4)≤2*Real.cosh (s/4) := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤2)
  apply Real.cosh_le_cosh.mpr
  rw [abs_of_nonneg (by linarith : 0 ≤ d/4),abs_of_nonneg (by linarith : 0 ≤ s/4)]
  linarith

/-- Exact positive physical-waist version of the actual based displacement. -/
theorem uniform_physical_based_displacement (d : ℝ) (hd : 0 < d) :
    ∃ c : ℝ,0<c ∧ ∀ s : ℝ,d ≤ s → ∀ γ : (sourceHom (2*Real.cosh (s/4))).range,
      γ≠1 → c≤dist UpperHalfPlane.I (γ • UpperHalfPlane.I) := by
  obtain ⟨c,hc,hgap⟩ := uniform_source_based_displacement (2*Real.cosh (d/4))
    (source_waist_parameter_gt_two d hd)
  exact ⟨c,hc,fun s hs γ hγ => hgap _ (physical_parameter_mono hd hs) γ hγ⟩

end WP.V5.Stage1.SupportBudget
