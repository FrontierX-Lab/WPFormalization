import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveGreenPartition
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCofiniteMarkedGreenPartition

/-! The nonzero part of the exact physical compact multiplier avoids the
actual deep cusp plates and the entire outward side of the marked waist. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification ConvexDomain
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CompactCoreBoundary

private theorem zero_of_partition_exterior_one {I : Type*} [Fintype I]
    (v : ℝ) (χ : I → ℝ) (i : I) (hχ : χ i = 1) (h : v^2 + ∑ j, χ j^2 = 1) : v = 0 := by
  classical
  have hBound : χ i ^ 2 ≤ ∑ j, χ j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (χ j)) (Finset.mem_univ i)
  rw [hχ,one_pow] at hBound
  nlinarith only [h,hBound,sq_nonneg v]

/-- Any actual primitive ordinary cusp with nonzero compact cutoff has
true primitive displacement at least twice its chosen depth. -/
theorem actual_retained_parabolic_displacement_lower
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (θ : OrbitSurface Γ → ℝ) (a : primitiveParabolics Γ) (e : ℝ)
    (hPlateau : ∀ q ∈ cuspClassRegionAt Γ e (Quotient.mk (parabolicCuspSetoid Γ) a), θ q = 0)
    (x : ℍ) (hx : θ (OrbitSurface.projection Γ x) ≠ 0) :
    2*e ≤ dist x (a.val • x) := by
  by_contra! h
  apply hx
  apply hPlateau
  rw [cuspClassRegionAt_mk,cuspRegion]
  exact ⟨x,h,rfl⟩

/-- The positive partition uses the true original transverse coordinate.
Its fixed plateau is one on the whole funnel and on a fixed actual
primitive-displacement neighborhood, uniformly through the small waist. -/
theorem actual_retained_positive_waist_displacement
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1) (i : BoundaryWall C)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (θ : OrbitSurface Γ → ℝ) (χ : Option (ParabolicCuspClass Γ) → OrbitSurface Γ → ℝ)
    (k : ℝ) (hk : |k| = translationLength (γ : SL(2, ℝ)))
    (hSide : ∀ x : ℍ, x ∈ wallOutside C o ho i ↔ 0 < k*(coordinates γ hγ x).1)
    (hRead : ∀ x ∈ wallOutside C o ho i ∪ displacementRegion γ (1/4),
      χ none (OrbitSurface.projection Γ x) =
        physicalEndExteriorCutoff (-(1/32)) (-(1/64)) (k*(coordinates γ hγ x).1))
    (hSq : ∀ q, θ q^2 + ∑ j, χ j q^2 = 1)
    (x : ℍ) (hx : θ (OrbitSurface.projection Γ x) ≠ 0) :
    x ∈ C ∧ 2 * Real.arsinh (1/256) ≤ dist x (γ • x) := by
  let P := OrbitSurface.projection Γ
  have hZero (y : ℍ) (hQ : P y = P x)
      (hy : y ∈ wallOutside C o ho i ∪ displacementRegion γ (1/4))
      (hR : -(1/64 : ℝ) ≤ k*(coordinates γ hγ y).1) : False := by
    have hOne' : χ none (P y) = 1 := (hRead y hy).trans
      (physical_end_cutoffs_right (by norm_num) hR).1
    apply hx
    change θ (P x) = 0
    rw [← hQ]
    exact zero_of_partition_exterior_one _ (fun j => χ j (P y)) none hOne' (hSq (P y))
  constructor
  · have hProj : P x ∈ imageDomain Γ C := by
      by_contra h
      have hOut := (image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv
        hgeo o ho hOne i).symm ▸ (show P x ∈ (imageDomain Γ C)ᶜ from h)
      obtain ⟨y,hy,hQ⟩ := hOut
      exact hZero y hQ (Or.inl hy) (by linarith [(hSide y).mp hy])
    obtain ⟨y,hy,hQ⟩ := hProj
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ y x).mp hQ
    exact hg ▸ hInv g y hy
  · by_contra! h
    have hE : Real.arsinh (1/256) < (1/4 : ℝ) := Real.sinh_lt_sinh.mp (by
      rw [Real.sinh_arsinh]
      linarith only [Real.self_le_sinh_iff.mpr (by norm_num : 0 ≤ (1/4 : ℝ))])
    let a := k*(coordinates γ hγ x).1
    have hA : |a| ≤ 2*Real.sinh (dist x (γ • x)/2) := by
      rw [show a = k*(coordinates γ hγ x).1 from rfl,abs_mul,hk]
      exact (actual_waist_scaled_transverse_displacement_bounds γ hγ x).1
    have hS : Real.sinh (dist x (γ • x)/2) < 1/256 := by
      rw [← Real.sinh_arsinh (1/256 : ℝ)]
      exact Real.sinh_lt_sinh.mpr (by linarith)
    have hR : -(1/64 : ℝ) ≤ a := by linarith only [neg_abs_le a,hA,hS]
    exact hZero x rfl (Or.inr (show x ∈ displacementRegion γ (1/4) from
      (show dist x (γ • x) < 2*(1/4 : ℝ) by linarith only [h,hE]))) hR

/-- The original parabolic peak removes the same compact multiplier
at every labelled cusp, including the third endpoint cusp. -/
theorem actual_end_partition_zero_of_cusp_plateau
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (θ : OrbitSurface Γ → ℝ) {J : Type*} [Fintype J]
    (χ : J → OrbitSurface Γ → ℝ) (hSq : ∀ q, θ q^2 + ∑ j, χ j q^2 = 1)
    (j : J) (e : ℝ) (c : ParabolicCuspClass Γ)
    (h : ∀ q ∈ cuspClassRegionAt Γ e c, χ j q = 1) :
    ∀ q ∈ cuspClassRegionAt Γ e c, θ q = 0 := by
  intro q hq
  exact zero_of_partition_exterior_one _ (fun j => χ j q) j (h q hq) (hSq q)

end WP.V5.Spectral.SchulzeExact
