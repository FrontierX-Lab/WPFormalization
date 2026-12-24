import Papers.WP.Proof.Spectral.OriginalNeumannForm.DomainGradientLocalComparison
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The original domain weak gradient as a genuine linear graph. The
normalized components keep the actual fundamental-piece measure. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.OriginalNeumannForm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalWeakForm

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
  (hI : (interior C).Nonempty)

/-- The actual weak-gradient graph before equipping it with its Hilbert norm. -/
def domainWeakGraph : Submodule ℂ (DomainL2 Γ C × DomainGradientLp Γ C) where
  carrier := {p | ∃ (u : Space Γ C → ℂ) (hu : MemLp u 2 (canonicalArea Γ C)) (gx gy : Plane → ℂ),
    WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy ∧
      ∃ hg : MemLp (normalizedWeakGradient gx gy) 2 (domainGradientMeasure Γ C),
        hu.toLp u = p.1 ∧ hg.toLp (normalizedWeakGradient gx gy) = p.2}
  zero_mem' := by
    have hG : normalizedWeakGradient 0 0 = 0 := by
      funext z
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [normalizedWeakGradient, pair]
    have hM : MemLp (normalizedWeakGradient 0 0) 2 (domainGradientMeasure Γ C) := by rw [hG]; exact MemLp.zero
    refine ⟨0,MemLp.zero,0,0,?_,hM,MemLp.toLp_zero _,?_⟩
    · rw [domainPlaneLift_zero]
      exact weakGradient_zero _
    · simp only [hG, MemLp.toLp_zero, Prod.snd_zero]
  add_mem' := by
    rintro p q ⟨u,hu,gx,gy,hG,hM,hP,hQ⟩ ⟨v,hv,hx,hy,hH,hN,hR,hS⟩
    have hSum : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (u + v)) (gx + hx) (gy + hy) := by
      rw [domainPlaneLift_add]
      exact weakGradient_add (planeInterior_isOpen C) hG hH
    have hMN : MemLp (normalizedWeakGradient (gx + hx) (gy + hy)) 2 (domainGradientMeasure Γ C) := by
      rw [normalizedWeakGradient_add]
      exact hM.add hN
    refine ⟨u + v, hu.add hv, gx + hx, gy + hy, hSum, hMN, ?_, ?_⟩
    · rw [MemLp.toLp_add hu hv, hP,hR]
      rfl
    · have hE : hMN.toLp (normalizedWeakGradient (gx + hx) (gy + hy)) =
          (hM.add hN).toLp (normalizedWeakGradient gx gy + normalizedWeakGradient hx hy) :=
        MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun (normalizedWeakGradient_add gx gy hx hy) z)
      rw [hE, MemLp.toLp_add hM hN,hQ,hS]
      rfl
  smul_mem' := by
    rintro a p ⟨u,hu,gx,gy,hG,hM,hP,hQ⟩
    have hProd : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (a • u)) (a • gx) (a • gy) := by
      rw [domainPlaneLift_smul]
      exact weakGradient_smul hG a
    have hAM : MemLp (normalizedWeakGradient (a • gx) (a • gy)) 2 (domainGradientMeasure Γ C) := by
      rw [normalizedWeakGradient_smul]
      exact hM.const_smul a
    refine ⟨a • u, hu.const_smul a, a • gx, a • gy, hProd, hAM, ?_, ?_⟩
    · rw [MemLp.toLp_const_smul a hu,hP]
      rfl
    · have hE : hAM.toLp (normalizedWeakGradient (a • gx) (a • gy)) =
          (hM.const_smul a).toLp (a • normalizedWeakGradient gx gy) :=
        MemLp.toLp_congr _ _ (Eventually.of_forall fun z => congrFun (normalizedWeakGradient_smul a gx gy) z)
      rw [hE, MemLp.toLp_const_smul a hM,hQ]
      rfl

/-- Convenient statement of literal membership in the original weak graph. -/
theorem mem_domainWeakGraph_iff (p : DomainL2 Γ C × DomainGradientLp Γ C) :
    p ∈ domainWeakGraph Γ C hI ↔
      ∃ (u : Space Γ C → ℂ) (hu : MemLp u 2 (canonicalArea Γ C)) (gx gy : Plane → ℂ),
        WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy ∧
          ∃ hg : MemLp (normalizedWeakGradient gx gy) 2 (domainGradientMeasure Γ C),
            hu.toLp u = p.1 ∧ hg.toLp (normalizedWeakGradient gx gy) = p.2 := Iff.rfl

/-- The original weak-gradient value is unique above a domain mass representative. -/
theorem domainWeakGraph_second_eq (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) {p q : DomainL2 Γ C × DomainGradientLp Γ C}
    (hp : p ∈ domainWeakGraph Γ C hI) (hq : q ∈ domainWeakGraph Γ C hI) (he : p.1 = q.1) : p.2 = q.2 := by
  obtain ⟨u,hu,gx,gy,hU,hM,hP,hQ⟩ := (mem_domainWeakGraph_iff Γ C hI p).mp hp
  obtain ⟨v,hv,hx,hy,hV,hN,hR,hS⟩ := (mem_domainWeakGraph_iff Γ C hI q).mp hq
  have hEq := (hu.toLp_eq_toLp_iff hv).mp (hP.trans (he.trans hR.symm))
  have hLift := domainPlaneLift_congr_ae Γ C hI hInv hc hEq
  have hDeriv := actual_domain_weak_gradient_unique_upstairs Γ C hI hgeo hU
    (weakGradientOn_congr_ae hV hLift.symm)
  rw [← hQ, ← hS]
  apply MemLp.toLp_congr
  filter_upwards [ae_restrict_of_ae hDeriv,
    ae_restrict_mem ((OrbitSurface.measurable_fundamentalDomain Γ).inter hc.measurableSet)] with z hz hzC
  obtain ⟨hx',hy'⟩ := hz hzC.2
  simp only [normalizedWeakGradient, planeCoordinates, hx', hy']

end WP.V5.Spectral.OriginalNeumannForm
