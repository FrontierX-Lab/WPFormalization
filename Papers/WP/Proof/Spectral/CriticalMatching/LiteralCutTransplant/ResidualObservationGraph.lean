import Papers.WP.Proof.Spectral.Funnel.Energy.RadialGraphTransplant
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.AnnulusTransport
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.ObservationNormalization
import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer

/-! The original observation is preserved on the transported noncompact
closed graph and can be normalized without touching the constant mode. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.IsometricTransplant
open WP.V5.Stage1.MovingObservation WP.V5.Stage1.CuspObservation
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

/-- A radial multiplier on the genuine outer side fixes every point of the
same closed core and hence both of its complete cusps. -/
theorem actual_outer_cutoff_one_on_core
    (Γ : Subgroup SL(2,ℝ)) (C : Set ℍ) (hC : GeodesicallyConvex C)
    (hInv : Invariant Γ C) (o : ℍ) (ho : o∈interior C)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ:SL(2,ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ))⊆frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re<0) (χ : ℝ→ℝ)
    (x : OrbitSurface Γ) (hx : x∈imageDomain Γ C) :
    actualFunnelRadialCutoff Γ γ hγ χ x=1 := by
  let P := conjugator γ hγ
  let E := axialFermiChart (γ:SL(2,ℝ)) hγ
  let S := Ioi (0:ℝ) ×ˢ Ico (0:ℝ) 1
  let p (v : S) := OrbitSurface.projection Γ (E.symm v.val)
  let f (v : S) := χ v.val.1
  change Function.extend p f (fun _=>1) x=1
  apply Function.extend_apply'
  rintro ⟨⟨v,hv⟩,he⟩
  change OrbitSurface.projection Γ (E.symm v)=x at he
  have hz : E.symm v∈C := by
    rw [←preimage_imageDomain Γ C hInv]
    change OrbitSurface.projection Γ (E.symm v)∈imageDomain Γ C
    rwa [he]
  have hSign := (boundaryAffine_neg_iff P o).mpr hSide
  have hCz := (boundaryAffine_domain_support C o hC ho P hAxis).2 (klein (E.symm v)) ⟨E.symm v,hz,rfl⟩
  simp only [centerOrientedAffine,hSign,ite_true] at hCz
  have heF : E.symm v=P • fermiPoint v.1 (translationLength (γ:SL(2,ℝ))*v.2) := by
    apply E.injective
    rw [Homeomorph.apply_symm_apply]
    exact (axialFermiChart_frame _ hγ v).symm
  have hvR : 0 < (P⁻¹ • E.symm v).re := by
    rw [heF,inv_smul_smul]
    change 0 < Real.exp _ * Real.sinh v.1 / Real.cosh v.1
    exact div_pos (mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr hv.1)) (Real.cosh_pos _)
  exact hCz.not_gt ((boundaryAffine_pos_iff P (E.symm v)).mpr hvR)

/-- The normalized characteristic observation across an actual
measure-preserving local marking. The source state only needs to agree
on the true band, so a noncompact funnel cutoff can be used directly. -/
theorem actual_closed_trial_observation_transport
    (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {U : Set (ActualPDE.Surface Γ)} {V : Set (ActualPDE.Surface Δ)}
    (hU : IsOpen U) (hV : IsOpen V) (e : U≃ₜ V)
    (hMP : MeasurePreserving e ((OrbitSurface.area Γ).comap Subtype.val)
      ((OrbitSurface.area Δ).comap Subtype.val))
    (A : Set (ActualPDE.Surface Γ)) (hA : MeasurableSet A) (hAU : A⊆U)
    (hfin : ActualPDE.surfaceArea Γ A≠⊤)
    (u w : ActualPDE.Surface Γ→ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (hEq : EqOn w u A) :
    let B := transportedSet e A
    let f := transport e (fun x : U=>w x.val)
    ∀ (hf : MemLp f 2 (ActualPDE.surfaceArea Δ)),
      ∃ (hB : MeasurableSet B) (hfinB : ActualPDE.surfaceArea Δ B≠⊤),
        ActualPDE.surfaceArea Δ B=ActualPDE.surfaceArea Γ A ∧ B⊆V ∧
        inner ℂ (normalizedObservationL2 Δ B hB hfinB) (hf.toLp f)=
          inner ℂ (normalizedObservationL2 Γ A hA hfin) (hu.toLp u) := by
  dsimp only
  intro hf
  have hB := transportedSet_measurable hU hV e A hA
  have hArea := transportedSet_measure hU hV e (OrbitSurface.area Γ) (OrbitSurface.area Δ) hMP A hA hAU
  have hfinB : ActualPDE.surfaceArea Δ (transportedSet e A)≠⊤ := hArea ▸ hfin
  refine ⟨hB,hfinB,hArea,transportedSet_subset e A,?_⟩
  rw [actual_observation_inner_eq_integral,actual_observation_inner_eq_integral,hArea,
    setIntegral_transport hU hV e (OrbitSurface.area Γ) (OrbitSurface.area Δ) hMP A hA hAU w]
  rw [setIntegral_congr_fun hA hEq]

/-- The literal closed differential graph is complex-linear, so division
by the observation preserves the actual graph and gives the exact
normalized residual bound with no control of the trial norm required. -/
theorem actual_unit_observation_graph_pair
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (h : ActualPDE.L2Space Δ) (p q : ActualOperator.H Δ)
    (hGraph : (p,q)∈ActualOperator.closedDifferentialGraph Δ)
    (β m ε : ℝ) (hm : 0 < m)
    (hLower : m≤(inner ℂ h p).re) (hError : ‖q-β • p‖≤ε) :
    ∃ p' q' : ActualOperator.H Δ, (p',q')∈ActualOperator.closedDifferentialGraph Δ ∧
      inner ℂ h p'=1 ∧ ‖q'-β • p'‖≤ε/m ∧
      ∃ a : ℂ,p'=a • p ∧ q'=a • q := by
  let a : ℂ := (inner ℂ h p)⁻¹
  have hNorm : m≤‖inner ℂ h p‖ := hLower.trans (Complex.re_le_norm _)
  have hn : inner ℂ h p≠0 := norm_pos_iff.mp (hm.trans_le hNorm)
  refine ⟨a • p,a • q,(ActualOperator.closedDifferentialGraph Δ).smul_mem a hGraph,?_,?_,⟨a,rfl,rfl⟩⟩
  · rw [inner_smul_right]
    exact inv_mul_cancel₀ hn
  · rw [smul_comm β a p,←smul_sub,norm_smul]
    change ‖(inner ℂ h p)⁻¹‖*‖q-β • p‖≤ε/m
    rw [norm_inv,div_eq_mul_inv,mul_comm ε]
    exact mul_le_mul (inv_anti₀ hm hNorm) hError (norm_nonneg _) (inv_nonneg.mpr hm.le)

end WP.V5.Stage1.LiteralCutTransplant
