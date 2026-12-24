import Papers.WP.Proof.Geometry.ActualReflectionOrbitSeparation
import Mathlib.Topology.MetricSpace.ProperSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

/-- Compact H balls contain only finitely many elements of the actual uniformly separated orbit. -/
theorem wallGenerated_finite_displacement (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (R : ℝ) :
    Set.Finite {A : wallGeneratedGroup Γ C o ho | dist o ((A : GL (Fin 2) ℝ) • o) ≤ R} := by
  obtain ⟨ε, hε, hsep⟩ := wallGenerated_orbit_separation Γ C hi hc hconv hgeo o ho
  obtain ⟨t, ht⟩ := (isCompact_closedBall o R).elim_finite_subcover
    (fun x : ℍ => ball x (ε / 3)) (fun _ => isOpen_ball)
    (by intro x _hx; exact mem_iUnion.mpr ⟨x, mem_ball_self (by positivity)⟩)
  have hs (x : ℍ) :
      Set.Finite {A : wallGeneratedGroup Γ C o ho | (A : GL (Fin 2) ℝ) • o ∈ ball x (ε / 3)} := by
    apply Set.Subsingleton.finite
    intro A hA B hB
    by_contra hne
    have hgap := hsep A B hne
    have ha : dist ((A : GL (Fin 2) ℝ) • o) x < ε / 3 := hA
    have hb : dist x ((B : GL (Fin 2) ℝ) • o) < ε / 3 := by
      simpa only [mem_ofPred_eq, mem_ball, dist_comm] using! hB
    have htri := dist_triangle ((A : GL (Fin 2) ℝ) • o) x ((B : GL (Fin 2) ℝ) • o)
    linarith
  have hf : (⋃ x ∈ (t : Set ℍ),
      {A : wallGeneratedGroup Γ C o ho | (A : GL (Fin 2) ℝ) • o ∈ ball x (ε / 3)}).Finite :=
    t.finite_toSet.biUnion (fun x _hx => hs x)
  apply hf.subset
  intro A hA
  have hb : (A : GL (Fin 2) ℝ) • o ∈ closedBall o R := by
    simpa only [mem_ofPred_eq, mem_closedBall, dist_comm] using! hA
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.mp (ht hb)
  exact mem_iUnion₂.mpr ⟨x, hxt, hx⟩

/-- Genuine compact K/L meeting elements are bounded in the original base displacement. -/
theorem wallGenerated_properlyDiscontinuous (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) :
    ProperlyDiscontinuousSMul (wallGeneratedGroup Γ C o ho) ℍ := by
  let : IsIsometricSMul (wallGeneratedGroup Γ C o ho) ℍ :=
    wallGenerated_isometric Γ C hi hconv o ho
  constructor
  intro K L hK hL
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall o
  obtain ⟨s, hs⟩ := hL.isBounded.subset_closedBall o
  apply (wallGenerated_finite_displacement Γ C hi hc hconv hgeo o ho (r + s)).subset
  rintro A ⟨y, ⟨x, hx, rfl⟩, hy⟩
  have hxr : dist x o ≤ r := hr hx
  have hys : dist o (A • x) ≤ s := by simpa only [mem_closedBall, dist_comm] using hs hy
  have htri := dist_triangle o (A • x) (A • o)
  have hiso := (isometry_smul ℍ A).dist_eq x o
  change dist o (A • o) ≤ r + s
  linarith

/-- The SAME concrete GL subgroup has a proper action on ENTIRE H in its inherited topology. -/
theorem wallGenerated_proper (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) : ProperSMul (wallGeneratedGroup Γ C o ho) ℍ := by
  let : DiscreteTopology (wallGeneratedGroup Γ C o ho) :=
    wallGenerated_discrete Γ C hi hc hconv hgeo o ho
  let : ProperlyDiscontinuousSMul (wallGeneratedGroup Γ C o ho) ℍ :=
    wallGenerated_properlyDiscontinuous Γ C hi hc hconv hgeo o ho
  exact properlyDiscontinuousSMul_iff_properSMul.mp inferInstance

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The normal original finite cut constructs its concrete subgroup, real normal expressions,
uniform orbit separation and proper ENTIRE H action without adding any group assumption. -/
theorem actual_cut_generated_group_proper (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    ∃ ho : z ∈ interior (pieceDomain Δ F z),
      let C := pieceDomain Δ F z
      let Γ := pieceGroup Δ F z
      let G := wallGeneratedGroup Γ C z ho
      (∀ A : GL (Fin 2) ℝ, A ∈ G ↔
        ∃ (w : List (BoundaryWall C)) (γ : Γ), List.IsChain (· ≠ ·) w ∧
          A = wallWord C z ho w * Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) ∧
      IsIsometricSMul G ℍ ∧
      (∃ ε > 0, ∀ A : G, A ≠ 1 → ε ≤ dist z ((A : GL (Fin 2) ℝ) • z)) ∧
      (∃ ε > 0, ∀ A B : G, A ≠ B →
        ε ≤ dist ((A : GL (Fin 2) ℝ) • z) ((B : GL (Fin 2) ℝ) • z)) ∧
      Function.Injective (fun A : G => (A : GL (Fin 2) ℝ) • z) ∧
      DiscreteTopology G ∧
      (∀ R : ℝ, Set.Finite {A : G | dist z ((A : GL (Fin 2) ℝ) • z) ≤ R}) ∧
      ProperlyDiscontinuousSMul G ℍ ∧ ProperSMul G ℍ := by
  have ho : z ∈ interior (pieceDomain Δ F z) := by
    rw [pieceDomain_interior_eq_component Δ F z hz]
    exact mem_cutComponent Δ F z hz
  have hi := pieceDomain_invariant Δ F z
  have hc := pieceDomain_closed Δ F z
  have hconv := pieceDomain_geodesicallyConvex Δ F z
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  exact ⟨ho, wallGenerated_mem_iff _ _ hi hconv z ho,
    wallGenerated_isometric _ _ hi hconv z ho,
    wallGenerated_uniform_gap _ _ hi hc hconv hgeo z ho,
    wallGenerated_orbit_separation _ _ hi hc hconv hgeo z ho,
    wallGenerated_orbit_injective _ _ hi hc hconv hgeo z ho,
    wallGenerated_discrete _ _ hi hc hconv hgeo z ho,
    wallGenerated_finite_displacement _ _ hi hc hconv hgeo z ho,
    wallGenerated_properlyDiscontinuous _ _ hi hc hconv hgeo z ho,
    wallGenerated_proper _ _ hi hc hconv hgeo z ho⟩

end WP.Geometry.HyperbolicModel.FiniteCut
