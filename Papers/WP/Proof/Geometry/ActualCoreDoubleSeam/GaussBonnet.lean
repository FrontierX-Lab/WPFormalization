import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories

/-! Gauss–Bonnet on the actual finite-area bordered quotient. The
closed geodesic boundary and cusp counts use the original group
and its original projected frontier. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.CoreDoubleSeam

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps

/-- The actual area of the projected bordered domain is
`2π (2g - 2 + n + k)`. The genus is the intrinsic cut genus of
the same quotient, and both end counts are geometric. -/
theorem original_bordered_gauss_bonnet
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hf : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤) :
    let B := borderedGeometry Γ C hi hc hconv hgeo o ho hB hf
    let χ : ℝ := 2 - 2 * (B.genus : ℝ) - (Nat.card (ParabolicCuspClass Γ) : ℝ) -
      (Nat.card (ConnectedComponents (boundary Γ C)) : ℝ)
    (OrbitSurface.area Γ (imageDomain Γ C)).toReal = -2 * Real.pi * χ ∧
    OrbitSurface.area Γ (imageDomain Γ C) =
      ENNReal.ofReal (2 * Real.pi * (2 * (B.genus : ℝ) - 2 +
        (Nat.card (ParabolicCuspClass Γ) : ℝ) +
        (Nat.card (ConnectedComponents (boundary Γ C)) : ℝ))) := by
  intro B χ
  have hArea : B.surface.area univ = OrbitSurface.area Γ (imageDomain Γ C) := by
    change (borderedGeometry Γ C hi hc hconv hgeo o ho hB hf).surface.area univ = _
    rw [borderedGeometry_surface]
    exact canonicalArea_univ Γ C hi hc
  have hEuler : (B.negativeEuler : ℝ) + 2 =
      2 * (B.genus : ℝ) + (B.cusps : ℝ) + (B.boundaries : ℝ) := by
    exact_mod_cast B.euler_eq
  have hCusps : B.cusps = Nat.card (ParabolicCuspClass Γ) :=
    borderedGeometry_cusps Γ C hi hc hconv hgeo o ho hB hf
  have hBoundary : B.boundaries = Nat.card (ConnectedComponents (boundary Γ C)) :=
    borderedGeometry_boundaries Γ C hi hc hconv hgeo o ho hB hf
  rw [hCusps, hBoundary] at hEuler
  have hχ : (B.negativeEuler : ℝ) = -χ := by
    dsimp only [χ]
    linarith
  have hGB := B.gauss_bonnet
  rw [hArea] at hGB
  constructor
  · rw [hGB, ENNReal.toReal_ofReal (by positivity), hχ]
    ring
  · rw [hGB, hχ]
    congr 1
    dsimp only [χ]
    ring

end WP.V5.Stage1.CoreDoubleSeam
