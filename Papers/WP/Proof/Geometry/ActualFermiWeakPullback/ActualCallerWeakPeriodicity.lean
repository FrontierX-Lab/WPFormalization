import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.ActualCallerWeakFermi

/-! Periodicity is obtained from the actual child deck generator. It holds
for the original quotient representative, without pointwise periodic weak
derivatives or a chosen smooth approximation. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open Axial Axial.Classification

theorem actual_domain_projection_smul (Gamma : Subgroup SL(2, ℝ)) (C : Set ℍ)
    (hInv : Invariant Gamma C) (base : C) (gamma : Gamma) (z : ℍ) :
    projection Gamma C base (gamma • z) = projection Gamma C base z := by
  by_cases hz : z ∈ C
  · apply Subtype.ext
    rw [projection_val_of_mem Gamma C base _ (hInv gamma z hz),
      projection_val_of_mem Gamma C base z hz]
    exact OrbitSurface.projection_smul Gamma gamma z
  · have hn : gamma • z ∉ C := by
      intro h
      have hi := hInv gamma⁻¹ (gamma • z) h
      exact hz (by simpa only [inv_smul_smul] using hi)
    simp only [projection, dite_eq_right hz, dite_eq_right hn]

theorem actual_domain_Fermi_pullback_value (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] (C : Set ℍ)
    (hI : (interior C).Nonempty) (u : Space Gamma C → ℂ)
    (A : SL(2, ℝ)) (ell : ℝ) (p : Plane) :
    ((domainPlaneLift Gamma C hI u ∘ moebiusPlane A) ∘ fermiPlane ell) p =
      u (projection Gamma C (basePoint C hI) (A • fermiPoint p.1 (ell * p.2))) := by
  simp only [Function.comp_apply]
  rw [show fermiPlane ell p =
    ((fermiPoint p.1 (ell * p.2)).re, (fermiPoint p.1 (ell * p.2)).im) from rfl,
    moebiusPlane_actual]
  let Z := A • fermiPoint p.1 (ell * p.2)
  change domainPlaneLift Gamma C hI u (Z.re, Z.im) = _
  simp only [domainPlaneLift, dite_eq_left Z.im_pos]
  congr 2

theorem actualCutLiftFermiChart_symm_add_one (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (delta : Gamma) (p : Plane) :
    (actualCutLiftFermiChart Gamma c delta).symm (p.1, p.2 + 1) =
      (cutLiftGenerator Gamma c delta : SL(2, ℝ)) •
        (actualCutLiftFermiChart Gamma c delta).symm p := by
  let u := Classes.representative Gamma c
  let gamma := (deckEquiv Gamma).symm u.deck
  have hdeck : u.deck = deckEquiv Gamma gamma :=
    ((deckEquiv Gamma).apply_symm_apply u.deck).symm
  have hg := representedAxis_hyperbolic Gamma u gamma hdeck
  have hper : Classes.length Gamma c = translationLength gamma :=
    representedAxis_period_eq Gamma u gamma hdeck
  have h := actual_frame_fermi_zpow gamma hg 1 p
  simp only [zpow_one, Int.cast_one] at h
  rw [actualCutLiftFermiChart_symm_frame, actualCutLiftFermiChart_symm_frame]
  dsimp only [actualCutLiftFrame]
  rw [hper]
  simpa only [cutLiftGenerator, u, gamma, Subgroup.coe_mul, Subgroup.coe_inv,
    mul_smul, inv_smul_smul] using congrArg (fun z : ℍ => (delta : SL(2, ℝ)) • z) h.symm

theorem actual_caller_domain_Fermi_periodic (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (delta : Gamma)
    (hfrontier : axisLift Gamma c delta ⊆ frontier (pieceDomain Gamma F z))
    (u : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ) :
    cylinderPeriodic
      ((domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) u ∘
          moebiusPlane (actualCutLiftFrame Gamma c delta)) ∘
            fermiPlane (Classes.length Gamma c)) := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let eta : K := ⟨cutLiftGenerator Gamma c delta,
    cutLiftGenerator_mem_pieceGroup Gamma F hs hd z hz c hc delta hfrontier⟩
  intro r theta
  rw [actual_domain_Fermi_pullback_value, actual_domain_Fermi_pullback_value,
    ← actualCutLiftFermiChart_symm_frame, ← actualCutLiftFermiChart_symm_frame,
    actualCutLiftFermiChart_symm_add_one Gamma c delta (r, theta)]
  exact congrArg u (actual_domain_projection_smul K C
    (pieceDomain_invariant Gamma F z) _ eta _)

end WP.V5.Stage1.FermiCollar
