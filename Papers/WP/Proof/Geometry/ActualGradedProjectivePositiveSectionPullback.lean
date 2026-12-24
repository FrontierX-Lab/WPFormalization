import Papers.WP.Proof.Geometry.ActualGradedProjectivePositivePullback
import Papers.WP.Proof.Geometry.ActualPulledLineSectionValue
import Papers.WP.Proof.Geometry.ActualProjectivePositiveCoordinateFrame
import Batteries.Tactic.OpenPrivate

/-! The comparison of actual positive lines carries each original
homogeneous coordinate section as an entire pulled module arrow. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.Geometry.ProjectiveConicO1

open private gradedMap_positive_transition
  from Papers.WP.Proof.Geometry.ActualGradedProjectivePositivePullback

private theorem actualUnitArrow_ext_top {X : Scheme.{0}} {M : X.Modules}
    {s t : unit X ⟶ M} (h : s.app ⊤ (1 : Γ(X, ⊤)) = t.app ⊤ (1 : Γ(X, ⊤))) : s = t := by
  apply ((globalHomEquiv X (unit X) M).symm).injective
  apply (unitSectionEquiv X M ⊤).injective
  exact h

variable {A B σ τ : Type} [CommRing A] [CommRing B]
variable [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
variable (G : ℕ → σ) (H : ℕ → τ) [GradedRing G] [GradedRing H]
variable (f : G →+*ᵍ H)
variable (hf : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f)
variable (x : Fin 3 → A) (hx : ∀ i, x i ∈ G 1)

local notation "π" => Proj.map f hf
local notation "yₚ" => (fun i => f (x i))
local notation "hyₚ" => (fun i => f.map_mem (hx i))

/-- The genuine whole pullback comparison takes the actual coordinate
arrow to the one made by the actual graded image of the coordinate. -/
theorem gradedMap_positivePullbackIso_coordinateArrow
    (hCover : (⨆ i, coordinateOpen H yₚ i) = ⊤) (j : Fin 3) :
    (unitPullbackIso π).inv ≫ (Scheme.Modules.pullback π).map
      (actualHomogeneousCoordinateArrow G x hx j) ≫
        (gradedMap_positivePullbackIso G H f hf x hx hCover).hom =
          actualHomogeneousCoordinateArrow H yₚ hyₚ j := by
  let L := positiveSheaf G x hx
  let M := positiveSheaf H yₚ hyₚ
  let s := actualHomogeneousCoordinateArrow G x hx j
  let t := actualHomogeneousCoordinateArrow H yₚ hyₚ j
  let c := (gradedMap_positivePullbackIso G H f hf x hx hCover).hom
  let Z := (Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv L M
  have hc : Z c = ThreeChartLineSheaf.coefficientPushforward π (coordinateOpen G x)
      (positiveUnit G x hx) (positiveUnit H yₚ hyₚ)
      (gradedMap_positive_transition G H f hf x hx) :=
    ThreeChartLineSheaf.pullbackComparison_adjunction _ _ _ _ _
  apply actualUnitArrow_ext_top
  have hSource : s.app ⊤ (1 : Γ(Proj G, ⊤)) = homogeneousSection G x hx j :=
    actualHomogeneousCoordinateArrow_value G x hx j
  have hTarget : t.app ⊤ (1 : Γ(Proj H, ⊤)) = homogeneousSection H yₚ hyₚ j :=
    actualHomogeneousCoordinateArrow_value H yₚ hyₚ j
  calc
    _ = (Z c).app ⊤ (s.app ⊤ (1 : Γ(Proj G, ⊤))) := actualPulledSectionValue π s c
    _ = homogeneousSection H yₚ hyₚ j := by
      rw [hSource, hc]
      exact gradedMap_positive_coordinate G H f hf x hx j
    _ = _ := hTarget.symm

end WP.Geometry.ProjectiveConicO1
