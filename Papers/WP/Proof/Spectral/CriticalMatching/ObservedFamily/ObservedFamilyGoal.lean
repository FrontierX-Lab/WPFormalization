import Papers.WP.Proof.Spectral.CriticalMatching.ObservedFamily.RangeInitialTrial
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.LocalObservedResidual
import Papers.WP.Proof.Spectral.CriticalMatching.SupportBudget.ProjectedSupportBudget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.ObservedFamily
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Local WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

/-- The ACTUAL local observed-model conclusion, to be constructed from the
proved initial trial and normal compact marking. This transparent proposition
is not an assumption supplied to any ordinary source interface. -/
def ActualObservedFamily {J : Set ℝ}
    [∀ s : J,DiscreteTopology (sourceHom (2*Real.cosh (s.val/4))).range]
    [∀ s : J,IsCancelSMul (sourceHom (2*Real.cosh (s.val/4))).range ℍ]
    (s₀ : J) (ζ : ℝ) : Prop :=
  let Γ := fun s : J => (sourceHom (2*Real.cosh (s.val/4))).range
  ∃ e E : ℝ,0<e ∧ e<E ∧ E<1/4 ∧ 2*Real.sinh E<1 ∧
    let A := fun s : J => actualCuspBand (Γ s) (rangeAElement (2*Real.cosh (s.val/4)))
      (firstCuspFrame (2*Real.cosh (s.val/4))) 1
      (Or.inl (rangeAElement_form _ (by have := Real.one_le_cosh (s.val/4);linarith)))
      (cuspCutHeight 1 E) (cuspCutHeight 1 e)
    ∃ (f g : ∀ s,ActualPDE.Surface (Γ s) → ℂ)
      (hF : ∀ s,ActualPDE.IsSmoothSquareIntegrable (Γ s) (f s))
      (hG : ∀ s,MemLp (g s) 2 (ActualPDE.surfaceArea (Γ s)))
      (hA : ∀ s,MeasurableSet (A s)) (hfin : ∀ s,ActualPDE.surfaceArea (Γ s) (A s)≠⊤),
      (∀ s,HasCompactSupport (f s) ∧
        (∀ z,ActualPDE.positiveHyperbolicExpression (Γ s) (f s) z=g s (OrbitSurface.projection (Γ s) z)) ∧
        ((hF s).2.toLp (f s),(hG s).toLp (g s))∈ActualOperator.closedDifferentialGraph (Γ s) ∧
        A s ⊆ OrbitSurface.projection (Γ s) '' CoreCover.coreDomain
          (sourcePSLHom (2*Real.cosh (s.val/4))).range ∧
        0<ActualPDE.surfaceArea (Γ s) (A s) ∧
        ‖normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s)‖=1) ∧
      ∃ δ T : ℝ,0<δ ∧ 0<T ∧
        (∀ s : J,|s.val-s₀.val|<δ →
          inner ℂ (normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s)) ((hF s).2.toLp (f s))=1 ∧
          inner ℂ ((hF s).2.toLp (f s)) (normalizedObservationL2 (Γ s) (A s) (hA s) (hfin s))=1 ∧
          ‖(hG s).toLp (g s)-(modelEnergy s.val:ℂ) • (hF s).2.toLp (f s)‖<ζ) ∧
        ∀ s : J,∀ p∈tsupport (f s) ∪ A s,
          Metric.infDist p (OrbitSurface.projection (Γ s) '' CoreCover.coreDomain
            (sourcePSLHom (2*Real.cosh (s.val/4))).range)≤T ∧
          ∀ z : ℍ,OrbitSurface.projection (Γ s) z=p →
            ∀ γ : Γ s,γ≠1 → ∀ (P : SL(2,ℝ)) (q : ℝ),q≠0 →
              (inFrame P γ=unipotent q ∨ inFrame P γ=-unipotent q) →
                Real.log ((P⁻¹ • z).im/|q|)≤T

/-- Pure equality transport of actual L² raw classes, retaining their actual
measure. It is used for the same returned marking, not independent choices. -/
theorem toLp_eq_of_raw_eq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℂ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (he : f=g) :
    hf.toLp f=hg.toLp g := by cases he;rfl

/-- Proof arguments for the SAME actual annulus do not change its vector. -/
theorem observation_eq_of_set_eq (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A B : Set (ActualPDE.Surface Γ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hfinA : ActualPDE.surfaceArea Γ A≠⊤) (hfinB : ActualPDE.surfaceArea Γ B≠⊤) (he : A=B) :
    normalizedObservationL2 Γ A hA hfinA=normalizedObservationL2 Γ B hB hfinB := by cases he;rfl

/-- Uniqueness of the actual raw descended companion follows from the real
quotient projection's surjectivity. -/
theorem actual_companion_unique (Γ : Subgroup SL(2,ℝ))
    (u v v' : ActualPDE.Surface Γ → ℂ)
    (h : ∀ z,ActualPDE.positiveHyperbolicExpression Γ u z=v (OrbitSurface.projection Γ z))
    (h' : ∀ z,ActualPDE.positiveHyperbolicExpression Γ u z=v' (OrbitSurface.projection Γ z)) : v=v' := by
  funext x
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
  exact (h z).symm.trans (h' z)

/-- The prescribed framed coordinates identify the entire moving upstairs
period rectangle, with both endpoints retained. -/
theorem framed_band_image_eq (P₀ P₁ : SL(2,ℝ)) (a b : ℝ) (φ : ℍ → ℍ)
    (h : ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc a b,
      φ (P₀ • horizontalCoordinates.symm (x,y))=P₁ • horizontalCoordinates.symm (x,y)) :
    φ '' framedCompactBand P₀ a b=framedCompactBand P₁ a b := by
  simp only [framedCompactBand,image_image]
  apply image_congr
  rintro ⟨x,y⟩ hxy
  exact h x hxy.1 y hxy.2

end WP.V5.Stage1.ObservedFamily
