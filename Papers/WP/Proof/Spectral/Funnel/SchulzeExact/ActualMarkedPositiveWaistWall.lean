import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReflectionWaistSupportingCore
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedWallSide
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPinchingClass
import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.FigureEight

/-! The same actual Euler primitive is the original waist boundary at
all positive parameters of the literal family. -/

noncomputable section
set_option autoImplicit false

open Set
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Stage1 WP.V5.Stage1.PantsGeneratingPair
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.FunnelEnergyProof
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

/-- The literal Euler matrix is hyperbolic at every positive waist. -/
theorem actual_literal_positive_marked_hyperbolic (s : ℝ≥0) (hs : s ≠ 0) :
    2 < |Matrix.trace (literalPinchingMarkedWord s.val).val| := by
  have h : 2 < |Matrix.trace ((originalWordEquiv s (markedUnitBlock true) : sourceGroup s) :
      SL(2, ℝ)).val| := by
    rw [originalWordEquiv_val]
    exact (markedUnitBlock_hyperbolic_iff s true).mpr hs
  have hEq := congrArg (fun A : SL(2, ℝ) => Matrix.trace A.val)
    (original_marked_pinching_word_readout s)
  rwa [hEq] at h

/-- The full marked Euler period equals the original positive waist. -/
theorem actual_literal_positive_marked_length (s : ℝ≥0) (hs : 0 < s.val) :
    translationLength (literalPinchingMarkedWord s.val) = s.val := by
  have hWord : literalPinchingMarkedWord s.val = generatingWord (2 * Real.cosh (s.val / 4)) 1 := by
    simp [literalPinchingMarkedWord,generatingWord]
  rw [hWord]
  exact actual_waist_length s.val hs

/-- The positive marked Euler primitive lies on the true convex core
frontier, with its exact original period and no proper root. -/
theorem exists_actual_marked_positive_waist_wall (t : Waist) :
    let s : ℝ≥0 := ⟨t.val,t.property.le⟩
    let Γ := sourceGroup s
    let C := coreDomain (sourceParabolicAtWaist t.val t.property).val.group
    let γ := originalWordEquiv s (markedUnitBlock true)
    ∃ hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|,
      ∃ i : BoundaryWall C,
        range (hyperbolicAxis γ hγ) = i.val ∧
        (∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ) ∧
        translationLength (γ : SL(2, ℝ)) = t.val := by
  dsimp only
  let s : ℝ≥0 := ⟨t.val,t.property.le⟩
  let Γ := sourceGroup s
  let C := coreDomain (sourceParabolicAtWaist t.val t.property).val.group
  let γ := originalWordEquiv s (markedUnitBlock true)
  have hs : s ≠ 0 := fun h => t.property.ne' (congrArg Subtype.val h)
  have hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
    rw [original_marked_pinching_word_readout s]
    exact actual_literal_positive_marked_hyperbolic s hs
  have hγMat : (γ : SL(2, ℝ)) = generatingWord (2 * Real.cosh (t.val / 4)) 1 := by
    change ((originalWordEquiv s (markedUnitBlock true) : sourceGroup s) : SL(2, ℝ)) = _
    rw [original_marked_pinching_word_readout s]
    change literalPinchingMarkedWord t.val = _
    simp only [literalPinchingMarkedWord,generatingWord,pow_one]
  let A := (γ : SL(2, ℝ))
  let a : PSL2 := QuotientGroup.mk A
  have ha (r : ℝ) : a • hyperbolicAxis A hγ r =
      hyperbolicAxis A hγ (r + translationLength A) := hyperbolicAxis_translates A hγ r
  have hRange := axisSet_eq_range a (hyperbolicAxis A hγ) (isometry_hyperbolicAxis A hγ)
    (translationLength A) (translationLength_pos A hγ) ha
  have hWall : range (hyperbolicAxis A hγ) ⊆ frontier C := by
    rw [← hRange]
    change axisSet (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2) ⊆ frontier C
    rw [hγMat]
    exact literal_waist_actual_core_frontier t
  let i : BoundaryWall C := ⟨range (hyperbolicAxis A hγ),conjugator A hγ,rfl,hWall⟩
  refine ⟨hγ,i,rfl,?_,?_⟩
  · intro g k hk he
    have h := congrArg (originalWordEquiv s).symm he
    rw [map_pow] at h
    exact (markedUnitBlock_noPower true) ((originalWordEquiv s).symm g) k hk
      (h.trans ((originalWordEquiv s).symm_apply_apply _))
  · rw [original_marked_pinching_word_readout s]
    exact actual_literal_positive_marked_length s t.property

end WP.V5.Spectral.SchulzeExact
