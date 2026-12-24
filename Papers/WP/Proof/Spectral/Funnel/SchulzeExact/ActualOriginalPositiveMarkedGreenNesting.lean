import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNestedGreenEndCutoffs
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteStableEndCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMarkedPositiveWaistWall

/-! The original positive marked end carries the exact outer transitions
provided by either its short-waist or its standard attached region. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel Axial Classification CyclicCoordinates ConvexDomain
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

private theorem actual_coordinates_congr {g h : SL(2, ℝ)} (he : g = h)
    (hg : 2 < |Matrix.trace g.val|) (hh : 2 < |Matrix.trace h.val|) (x : ℍ) :
    (coordinates g hg x).1 = (coordinates h hh x).1 := by
  subst h
  rfl

private theorem actual_axis_congr {g h : SL(2, ℝ)} (he : g = h)
    (hg : 2 < |Matrix.trace g.val|) (hh : 2 < |Matrix.trace h.val|) :
    range (hyperbolicAxis g hg) = range (hyperbolicAxis h hh) := by
  subst h
  rfl

/-- For the original fixed positive frame, the exact radial plateau
formulas on its physical end identify the whole complete lifted cutoffs. -/
theorem actual_positive_marked_cutoff_complete_of_native_region
    (s : ℝ≥0) (hs : 0 < s.val)
    (C : Set ℍ) (hConv : GeodesicallyConvex C) (hInv : Invariant (sourceGroup s) C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (γ : sourceGroup s) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hγEq : (γ : SL(2, ℝ)) = literalPinchingMarkedWord s.val)
    (hi : range (hyperbolicAxis γ hγ) = i.val)
    (k : ℝ) (hk : |k| = s.val)
    (hSide : ∀ x : ℍ, x ∈ wallOutside C o ho i ↔ 0 < k * (coordinates γ hγ x).1)
    (V : Set ℍ) (J : OrbitSurface (sourceGroup s) → ℝ) (f : ℝ → ℝ)
    (hOn : ∀ x ∈ V, J (OrbitSurface.projection (sourceGroup s) x) = f (k * (coordinates γ hγ x).1))
    (hOff : ∀ x ∉ V, f (k * (coordinates γ hγ x).1) = 0) (a t : ℝ) :
    actualGreenEndCutoffLift V J (literalPositivePinchingPoint s.val hs a t) = f (-a) := by
  let δ := literalPinchingMarkedWord s.val
  have hHyp : 2 < |Matrix.trace δ.val| := actual_literal_positive_marked_hyperbolic s
    (fun h => hs.ne' (congrArg Subtype.val h))
  have hAxis : range (hyperbolicAxis δ hHyp) = i.val :=
    (actual_axis_congr hγEq hγ hHyp).symm.trans hi
  have hLen : translationLength δ = s.val := actual_literal_positive_marked_length s hs
  have hParabolic : parabolicA (2 * Real.cosh (s.val / 4)) ∈ sourceGroup s := by
    let w := 2 * Real.cosh (s.val / 4)
    change parabolicA w ∈ twoParabolicSLGroup w
    exact Subgroup.subset_closure (Or.inl rfl)
  have hCoord := actual_coordinates_congr hγEq hγ hHyp
  exact actual_positive_marked_green_cutoff_complete_stable_area s.val hs hHyp hLen
    (sourceGroup s) C hConv hInv o ho i hAxis hParabolic k hk (fun x => hCoord x ▸ hSide x) V J f
    (fun x hx => hCoord x ▸ hOn x hx) (fun x hx => hCoord x ▸ hOff x hx) a t

/-- The two true outer functions and the original observer give one
nested cutoff record in the exact original positive marked geometry. -/
theorem actual_positive_marked_green_nesting_of_native_region
    (s : ℝ≥0) (hs : 0 < s.val)
    (C : Set ℍ) (hConv : GeodesicallyConvex C) (hInv : Invariant (sourceGroup s) C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (γ : sourceGroup s) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hγEq : (γ : SL(2, ℝ)) = literalPinchingMarkedWord s.val)
    (hi : range (hyperbolicAxis γ hγ) = i.val)
    (k : ℝ) (hk : |k| = s.val)
    (hSide : ∀ x : ℍ, x ∈ wallOutside C o ho i ↔ 0 < k * (coordinates γ hγ x).1)
    (V : Set ℍ) (A B A₁ B₁ A₂ B₂ : ℝ)
    (hBA : B < A) (hAB₁ : A ≤ B₁) (hBA₁ : B₁ < A₁) (hA₁B₂ : A₁ ≤ B₂) (hBA₂ : B₂ < A₂)
    (J κ X : OrbitSurface (sourceGroup s) → ℝ)
    (hJ : tsupport J ⊆ OrbitSurface.projection (sourceGroup s) '' V)
    (hRead : ∀ a t, actualGreenEndCutoffLift V J (literalPositivePinchingPoint s.val hs a t) =
      physicalEndExteriorCutoff (-A) (-B) (-a))
    (hκ : Continuous κ) (hX : Continuous X)
    (hκS : tsupport κ ⊆ OrbitSurface.projection (sourceGroup s) '' V)
    (hXS : tsupport X ⊆ OrbitSurface.projection (sourceGroup s) '' V)
    (hκD : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift (sourceGroup s) (fun q => (κ q : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet)
    (hXD : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift (sourceGroup s) (fun q => (X q : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet)
    (hOnκ : ∀ x ∈ V, κ (OrbitSurface.projection (sourceGroup s) x) =
      physicalEndExteriorCutoff (-A₁) (-B₁) (k * (coordinates γ hγ x).1))
    (hOnX : ∀ x ∈ V, X (OrbitSurface.projection (sourceGroup s) x) =
      physicalEndExteriorCutoff (-A₂) (-B₂) (k * (coordinates γ hγ x).1))
    (hOff : ∀ x ∉ V, k * (coordinates γ hγ x).1 ≤ -A₂) :
    Nonempty (ActualNestedGreenEndCutoffs (sourceGroup s) V J
      (fun x : ℝ × ℝ => literalPositivePinchingPoint s.val hs x.1 x.2)
      (fun x => -x.1) (-A₁) (-B₁) (-A₂) (-B₂)) := by
  let Γ := sourceGroup s
  let p := fun x : ℝ × ℝ => literalPositivePinchingPoint s.val hs x.1 x.2
  let r := fun x : ℝ × ℝ => -x.1
  have hp : V ⊆ range p := fun y _ => surjective_literal_positive_pinching_cell s.val hs y
  have hReadκ (x : ℝ × ℝ) :
      actualGreenEndCutoffLift V κ (p x) = physicalEndExteriorCutoff (-A₁) (-B₁) (r x) :=
    actual_positive_marked_cutoff_complete_of_native_region s hs C hConv hInv o ho i γ hγ hγEq hi
      k hk hSide V κ _ hOnκ
      (fun y hy => (physical_end_cutoffs_left (neg_lt_neg hBA₁)
        ((hOff y hy).trans (neg_le_neg (hA₁B₂.trans hBA₂.le)))).1) x.1 x.2
  have hReadX (x : ℝ × ℝ) :
      actualGreenEndCutoffLift V X (p x) = physicalEndExteriorCutoff (-A₂) (-B₂) (r x) :=
    actual_positive_marked_cutoff_complete_of_native_region s hs C hConv hInv o ho i γ hγ hγEq hi
      k hk hSide V X _ hOnX
      (fun y hy => (physical_end_cutoffs_left (neg_lt_neg hBA₂) (hOff y hy)).1) x.1 x.2
  refine ⟨⟨κ,X,hκ,hX,hκS,hXS,hκD,hXD,?_,?_,hReadκ,hReadX⟩⟩
  · exact actual_green_cutoff_one_on_inner_support_of_complete_readout Γ V p hp r _ _ _ _
      (neg_lt_neg hBA) (neg_lt_neg hBA₁) (neg_le_neg hAB₁) J κ hκ hJ
      (fun x => hRead x.1 x.2) hReadκ
  · exact actual_green_cutoff_one_on_inner_support_of_complete_readout Γ V p hp r _ _ _ _
      (neg_lt_neg hBA₁) (neg_lt_neg hBA₂) (neg_le_neg hA₁B₂) κ X hX hκS hReadκ hReadX

end WP.V5.Spectral.SchulzeExact
