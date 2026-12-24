import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainWeakGraph
import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainGradientLocalLimit
import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainLocalMass

/-! The graph of the original normalized weak gradient is closed on the
actual domain mass and fundamental-piece spaces. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm

private theorem normalize_unnormalized_gradient (v : ℍ → GradientPair) :
    normalizedWeakGradient (planeGradientComponent v 0) (planeGradientComponent v 1) = v := by
  funext z
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [normalizedWeakGradient, pair, planeGradientComponent_coordinates,
    z.im_ne_zero]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
  (hI : (interior C).Nonempty)

set_option maxHeartbeats 2000000 in
/-- No trace restriction is imposed when taking limits of the actual weak-gradient graph. -/
theorem isClosed_domainWeakGraph (hInv : Invariant Γ C) (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C) :
    IsClosed (domainWeakGraph Γ C hI : Set (DomainL2 Γ C × DomainGradientLp Γ C)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro p x hp hpx
  have hData (n : ℕ) := (mem_domainWeakGraph_iff Γ C hI (p n)).mp (hp n)
  choose U hU gx gy hW hG hMass hGrad using hData
  have hUL : Tendsto (fun n => (hU n).toLp (U n)) atTop (𝓝 x.1) := by
    have h : Tendsto (fun n => (p n).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hpx
    exact h.congr (fun n => (hMass n).symm)
  have hGL : Tendsto (fun n => (hG n).toLp (normalizedWeakGradient (gx n) (gy n))) atTop (𝓝 x.2) := by
    have h : Tendsto (fun n => (p n).2) atTop (𝓝 x.2) := (continuous_snd.tendsto x).comp hpx
    exact h.congr (fun n => (hGrad n).symm)
  obtain ⟨k,hk,v,hv,hvFD⟩ := exists_domainGradient_aeLimit Γ C hI hInv hc hgeo U gx gy hW x.2 hG hGL
  let f : Space Γ C → ℂ := x.1
  let hf : MemLp f 2 (canonicalArea Γ C) := Lp.memLp x.1
  have hF : hf.toLp f = x.1 := Lp.ext hf.coeFn_toLp
  have hu : Tendsto (fun n => (hU (k n)).toLp (U (k n))) atTop (𝓝 (hf.toLp f)) := by
    rw [hF]
    exact hUL.comp hk.tendsto_atTop
  have hLoc := localL2Tendsto_domainPlaneLift Γ C hI hInv hc (U ∘ k) f (fun n => hU (k n)) hf hu
  have hC : CauchySeq (fun n => (hG (k n)).toLp (normalizedWeakGradient (gx (k n)) (gy (k n)))) :=
    (hGL.comp hk.tendsto_atTop).cauchySeq
  have hDeriv (j : Fin 2) := domainGradientComponent_localL2Tendsto Γ C hI hInv hc hgeo (U ∘ k)
    (gx ∘ k) (gy ∘ k) (fun n => hW (k n)) (fun n => hG (k n)) hC v hv j
  let vx := planeGradientComponent v 0
  let vy := planeGradientComponent v 1
  have hWeak : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) vx vy := by
    refine weakGradientOn_of_localL2Tendsto (planeInterior C) (planeInterior_isOpen C)
      (fun n => domainPlaneLift Γ C hI (U (k n))) (gx ∘ k) (gy ∘ k)
      (domainPlaneLift Γ C hI f) vx vy hLoc ?_ ?_ (fun n => hW (k n))
    · simpa only [domainGradientComponent, Matrix.cons_val_zero] using hDeriv 0
    · simpa only [domainGradientComponent, Matrix.cons_val_one, Matrix.cons_val_zero] using hDeriv 1
  have hE : normalizedWeakGradient vx vy =ᵐ[domainGradientMeasure Γ C] x.2 :=
    (normalize_unnormalized_gradient v).symm ▸ hvFD
  have hLp := (Lp.memLp x.2).ae_eq hE.symm
  exact (mem_domainWeakGraph_iff Γ C hI x).mpr ⟨f,hf,vx,vy,hWeak,hLp,hF,Lp.ext (hLp.coeFn_toLp.trans hE)⟩

end WP.V5.Spectral.OriginalNeumannForm
