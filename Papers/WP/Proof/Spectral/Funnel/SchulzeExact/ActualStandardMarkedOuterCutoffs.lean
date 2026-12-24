import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualStandardWaistRadialPlateaus

/-! Two independent outer Green transitions fit strictly inside any
standard original positive waist collar that contains their support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification CyclicCoordinates
open WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

/-- Every original positive attached standard collar realizes the two
nested radial transitions once their depths lie inside the collar. -/
theorem exists_actual_nested_standard_marked_green_cutoffs
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (R A₁ B₁ A₂ B₂ : ℝ)
    (hR : R ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (hB₁ : 0 < B₁) (hBA₁ : B₁ < A₁) (hNest : A₁ < B₂) (hBA₂ : B₂ < A₂)
    (hA₂ : A₂ < translationLength (γ : SL(2, ℝ)) * Real.sinh R) :
    let W := wallOutside C o ho i
    let V := W ∪ {x : ℍ | infDist x i.val < R}
    let π := OrbitSurface.projection Γ
    let Good (u : OrbitSurface Γ → ℝ) := Continuous u ∧ tsupport u ⊆ π '' V ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (u q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet
    ∃ (κ X : OrbitSurface Γ → ℝ) (k : ℝ), Good κ ∧ Good X ∧
      |k| = translationLength (γ : SL(2, ℝ)) ∧
      (∀ x ∈ V, κ (π x) = physicalEndExteriorCutoff (-A₁) (-B₁) (k * (coordinates γ hγ x).1)) ∧
      (∀ x ∈ V, X (π x) = physicalEndExteriorCutoff (-A₂) (-B₂) (k * (coordinates γ hγ x).1)) ∧
      (∀ x, x ∈ W ↔ 0 < k * (coordinates γ hγ x).1) ∧
      (∀ x ∉ V, k * (coordinates γ hγ x).1 ≤ -A₂) ∧ ∀ q ∈ tsupport κ, X q = 1 := by
  intro W V π Good
  obtain ⟨r,k,hk,hK,hKV,hr,hLeft,_,hRead,hSide,hOff⟩ :=
    exists_actual_standard_waist_radial_plateaus Γ C hInv hc hconv hgeo o ho hOne
      γ hγ hPrim i hi R A₂ B₂ hR (hB₁.trans (hBA₁.trans hNest)) hBA₂ hA₂
  have hO : IsOpen (π '' V) := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    ((isOpen_wallOutside C o ho i).union (isOpen_lt (continuous_infDist_pt _) continuous_const))
  obtain ⟨κ,hκ,hκSupp,hκSmooth,hκRead,_⟩ := exists_actual_embedded_radial_cutoff Γ (π '' V) _
    hO hK hKV r (-A₁) (-B₁) (neg_lt_neg hBA₁) hr
    (fun q hq hNot => (hLeft q hq hNot).trans (neg_le_neg (hNest.trans hBA₂).le))
  obtain ⟨X,hX,hXSupp,hXSmooth,hXRead,_⟩ := exists_actual_embedded_radial_cutoff Γ (π '' V) _
    hO hK hKV r (-A₂) (-B₂) (neg_lt_neg hBA₂) hr hLeft
  refine ⟨κ,X,k,⟨hκ,hκSupp.trans hKV,hκSmooth⟩,⟨hX,hXSupp.trans hKV,hXSmooth⟩,
    hk,?_,?_,hSide,hOff,?_⟩
  · intro x hx
    rw [hκRead _ ⟨x,hx,rfl⟩,hRead x hx]
  · intro x hx
    rw [hXRead _ ⟨x,hx,rfl⟩,hRead x hx]
  · exact actual_radial_cutoff_one_on_inner_support Γ (π '' V) r _ _ _ _
      (neg_lt_neg hBA₁) (neg_lt_neg hBA₂) (neg_le_neg hNest.le) κ X hX (hκSupp.trans hKV)
      hκRead hXRead

end WP.V5.Spectral.SchulzeExact
