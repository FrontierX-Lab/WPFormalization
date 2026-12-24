import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualWaistRadialPlateaus

/-! Fixed outer transitions on the original marked short waist stay in
its genuine attached end, with room between the derivative bands. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

set_option maxHeartbeats 1000000 in
-- The two outer cutoffs are supported in the same closed physical waist band.
/-- The original marked short waist admits two true outer cutoffs with
fixed separated signed radial transitions and exact quotient readouts. -/
theorem exists_actual_nested_short_marked_green_cutoffs
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (hl : translationLength (γ : SL(2, ℝ)) < 1 / 16) :
    let W := wallOutside C o ho i
    let V := W ∪ displacementRegion γ (1 / 4)
    let π := OrbitSurface.projection Γ
    let Good (u : OrbitSurface Γ → ℝ) := Continuous u ∧ tsupport u ⊆ π '' V ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (u q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet
    ∃ (κ X : OrbitSurface Γ → ℝ) (k : ℝ), Good κ ∧ Good X ∧
      |k| = translationLength (γ : SL(2, ℝ)) ∧
      (∀ x ∈ V, κ (π x) = physicalEndExteriorCutoff (-(3 / 32)) (-(5 / 64))
        (k * (coordinates γ hγ x).1)) ∧
      (∀ x ∈ V, X (π x) = physicalEndExteriorCutoff (-(5 / 32)) (-(1 / 8))
        (k * (coordinates γ hγ x).1)) ∧
      (∀ x, x ∈ W ↔ 0 < k * (coordinates γ hγ x).1) ∧
      (∀ x ∉ V, k * (coordinates γ hγ x).1 ≤ -(5 / 32)) ∧
      ∀ q ∈ tsupport κ, X q = 1 := by
  intro W V π Good
  let K := π '' closure W ∪
    WP.Geometry.HyperbolicCusps.closedDisplacementImage Γ γ (1 / 4)
  obtain ⟨r,hO,hK,hKV,_,hr,_,_,k,hk,hRead,hSide,_⟩ :=
    exists_actual_short_waist_radial_plateaus_oriented Γ C hInv hc hconv hgeo o ho hOne
      γ hγ hPrim i hi hl
  have hBound (x : ℍ) (hxW : x ∉ W) (hxD : (1 / 4 : ℝ) ≤ dist x ((γ : SL(2, ℝ)) • x)) :
      k * (coordinates γ hγ x).1 ≤ -(5 / 32) := by
    have hNonpos : k * (coordinates γ hγ x).1 ≤ 0 := le_of_not_gt (fun h => hxW ((hSide x).mpr h))
    have hDis := (actual_waist_scaled_transverse_displacement_bounds γ hγ x).2
    rw [← hk,← abs_mul,abs_of_nonpos hNonpos] at hDis
    rw [hk] at hDis
    linarith
  have hLeft (q : OrbitSurface Γ) (hq : q ∈ π '' V) (hNot : q ∉ K) : r q ≤ -(5 / 32) := by
    obtain ⟨x,hx,rfl⟩ := hq
    rw [hRead x hx]
    apply hBound x
    · exact fun h => hNot (Or.inl ⟨x,subset_closure h,rfl⟩)
    · by_contra! hd
      exact hNot (Or.inr ⟨x,hd.le,rfl⟩)
  have hOff (x : ℍ) (hx : x ∉ V) : k * (coordinates γ hγ x).1 ≤ -(5 / 32) := by
    apply hBound x (fun h => hx (Or.inl h))
    by_contra! hd
    exact hx (Or.inr (show dist x ((γ : SL(2, ℝ)) • x) < 2 * (1 / 4 : ℝ) by linarith))
  obtain ⟨κ,hκ,hκSupp,hκSmooth,hκRead,_⟩ := exists_actual_embedded_radial_cutoff Γ (π '' V) K
    hO hK hKV r (-(3 / 32)) (-(5 / 64)) (by norm_num) hr
    (fun q hq hNot => (hLeft q hq hNot).trans (by norm_num))
  obtain ⟨X,hX,hXSupp,hXSmooth,hXRead,_⟩ := exists_actual_embedded_radial_cutoff Γ (π '' V) K
    hO hK hKV r (-(5 / 32)) (-(1 / 8)) (by norm_num) hr hLeft
  refine ⟨κ,X,k,⟨hκ,hκSupp.trans hKV,hκSmooth⟩,⟨hX,hXSupp.trans hKV,hXSmooth⟩,
    hk,?_,?_,hSide,hOff,?_⟩
  · intro x hx
    rw [hκRead _ ⟨x,hx,rfl⟩,hRead x hx]
  · intro x hx
    rw [hXRead _ ⟨x,hx,rfl⟩,hRead x hx]
  · exact actual_radial_cutoff_one_on_inner_support Γ (π '' V) r _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) κ X hX (hκSupp.trans hKV) hκRead hXRead

end WP.V5.Spectral.SchulzeExact
