import Papers.WP.Proof.Geometry.FiniteReflectionChamberDeck
import Papers.WP.Proof.Geometry.ActualEvenChamberFold

/-! Actual folded coordinates on the determinant-one quotient of a finite
disjoint reflection chamber. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial

private theorem bottom_invariant_fold (C : Set ℍ) : Invariant (⊥ : Subgroup SL(2, ℝ)) C := by
  intro g z hz
  have h : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.property)
  simpa [h] using hz

private instance bottom_cancel_fold : IsCancelSMul (⊥ : Subgroup SL(2, ℝ)) ℍ := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g _ _
  exact Subtype.ext (Subgroup.mem_bot.mp g.property)

private def bottomChamberHomeomorph (C : Set ℍ) : C ≃ₜ Space ⊥ C := by
  let p := restrictedProjection (⊥ : Subgroup SL(2, ℝ)) C
  have hInj : Function.Injective p := by
    intro x y he
    obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff (⊥ : Subgroup SL(2, ℝ)) x.val y.val).mp
      (congrArg Subtype.val he)
    have h : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.property)
    apply Subtype.ext
    simpa only [h, one_smul] using hg
  have hq := restrictedProjection_openQuotient _ C (bottom_invariant_fold C)
  exact (Equiv.ofBijective p ⟨hInj, hq.surjective⟩).toHomeomorphOfContinuousOpen
    hq.continuous hq.isOpenMap

/-- Each point of the original even quotient has a canonical continuous
folded point in the physical chamber. Its two lifts are the literal
identity lift and the reflected lift of that same point. -/
theorem exists_finiteReflectionChamberFold {ι : Type*} [Finite ι] (P : ι → SL(2, ℝ))
    (hDisjoint : Pairwise fun i j =>
      Disjoint {z : ℍ | ((P i)⁻¹ • z).re ≤ 0} {z : ℍ | ((P j)⁻¹ • z).re ≤ 0})
    (o : ℍ) (ho : ∀ i, 0 < ((P i)⁻¹ • o).re) (i : ι) :
    let C := finiteReflectionChamber P
    let Γ := finiteReflectionChamberEvenGroup P o ho
    ∃ F : OrbitSurface Γ → C, Continuous F ∧
      (∀ z : C, F (OrbitSurface.projection Γ z.val) = z) ∧
      (∀ z : C, F (OrbitSurface.projection Γ (reflectionLift (P i) • z.val)) = z) ∧
      ∀ p, p = OrbitSurface.projection Γ (F p).val ∨
        p = OrbitSurface.projection Γ (reflectionLift (P i) • (F p).val) := by
  let C := finiteReflectionChamber P
  let Δ : Subgroup SL(2, ℝ) := ⊥
  let Γ := finiteReflectionChamberEvenGroup P o ho
  let hi := bottom_invariant_fold C
  have hmem := mem_interior_finiteReflectionChamber P o ho
  let W := finiteReflectionChamberWall P hDisjoint i
  have hClosed := isClosed_finiteReflectionChamber P
  have hConv := geodesicallyConvex_finiteReflectionChamber P
  have hGeo := locallyGeodesicBoundary_finiteReflectionChamber P hDisjoint
  have hz : conjugateAxis (P i) 0 ∈ frontier C := W.property.choose_spec.2 (mem_range_self 0)
  let : Nonempty (boundary Δ C) := ⟨boundaryProjection Δ C hi hClosed ⟨_, hz⟩⟩
  let : DiscreteTopology (wallEvenSL Δ C o hmem) :=
    wallEvenSL_discrete Δ C hi hClosed hConv hGeo o hmem
  obtain ⟨f, hf, hfL, hfR⟩ := exists_wallEven_chamberFold Δ C o hmem hi hClosed hConv hGeo W
  let e := bottomChamberHomeomorph C
  let F : OrbitSurface Γ → C := e.symm ∘ f
  have hRActual := finiteReflectionChamberWall_reflection P hDisjoint o ho i
  have hLeft (z : C) : wallLeftMap Δ C o hmem (e z) = OrbitSurface.projection Γ z.val :=
    wallLeftMap_restricted Δ C o hmem z
  have hRight (z : C) :
      wallRightMap Δ C o hmem W (e z) =
        OrbitSurface.projection Γ (reflectionLift (P i) • z.val) := by
    rw [show e z = restrictedProjection Δ C z from rfl, wallRightMap_restricted, hRActual]
    rfl
  refine ⟨F, e.symm.continuous.comp hf.continuous, ?_, ?_, fun p => ?_⟩
  · intro z
    rw [← hLeft z]
    change e.symm (f (wallLeftMap Δ C o hmem (e z))) = z
    rw [hfL, e.symm_apply_apply]
  · intro z
    rw [← hRight z]
    change e.symm (f (wallRightMap Δ C o hmem W (e z))) = z
    rw [hfR, e.symm_apply_apply]
  · have hp : p ∈ range (wallLeftMap Δ C o hmem) ∪ range (wallRightMap Δ C o hmem W) := by
      rw [wallMaps_whole_cover Δ C o hmem hi hClosed hConv hGeo W]
      trivial
    rcases hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · left
      change wallLeftMap Δ C o hmem q =
        OrbitSurface.projection Γ (e.symm (f (wallLeftMap Δ C o hmem q))).val
      rw [hfL, ← hLeft, e.apply_symm_apply]
    · right
      change wallRightMap Δ C o hmem W q = OrbitSurface.projection Γ
        (reflectionLift (P i) • (e.symm (f (wallRightMap Δ C o hmem W q))).val)
      rw [hfR, ← hRight, e.apply_symm_apply]

end WP.Geometry.HyperbolicModel.ConvexDomain
