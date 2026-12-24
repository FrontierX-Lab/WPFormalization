import Papers.WP.Proof.Geometry.Node.ProjectiveConicO1GlobalPullback

/-! The positive line of an actual projective scheme pulls back to the
positive line of its pulled homogeneous coordinates. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization TopologicalSpace Opposite

namespace WP.Geometry.ProjectiveConicO1

variable {A B σ τ : Type} [CommRing A] [CommRing B]
variable [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
variable (G : ℕ → σ) (H : ℕ → τ) [GradedRing G] [GradedRing H]
variable (f : G →+*ᵍ H)
variable (hf : HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f)
variable (x : Fin 3 → A) (hx : ∀ i, x i ∈ G 1)

local notation "π" => Proj.map f hf
local notation "yₚ" => (fun i => f (x i))
local notation "hyₚ" => (fun i => f.map_mem (hx i))

/-- The actual graded morphism pulls the homogeneous ratio back literally in
its whole degree-zero affine chart. -/
theorem gradedMap_positive_ratio (i j : Fin 3) :
    (π).appLE (coordinateOpen G x i) (coordinateOpen H yₚ i)
      (Proj.map_preimage_basicOpen f hf (x i)).symm.le
      (ratio G x hx i j) = ratio H yₚ hyₚ i j := by
  let a := Away.mk G (hx i) 1 (x j) (by simpa using hx j)
  calc
    _ = Proj.awayToSection H (f (x i)) (Away.map f (x i) a) :=
      ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE f hf (hx i)) a
    _ = _ := by
      change Proj.awayToSection H (f (x i))
        (Away.map f (x i) (Away.mk G (hx i) 1 (x j) (by simpa using hx j))) = _
      rw [Away.map_mk]
      rfl

theorem gradedMap_positive_ratioOn (W : (Proj G).Opens) (V : (Proj H).Opens)
    (hV : V ≤ π ⁻¹ᵁ W) (i j : Fin 3) (hi : W ≤ coordinateOpen G x i) :
    (π).appLE W V hV (ratioOn G x hx W i j hi) =
      ratioOn H yₚ hyₚ V i j
        (hV.trans ((Opens.map (π).base).map (homOfLE hi)).le) := by
  change ((Proj G).presheaf.map (homOfLE hi).op ≫ (π).appLE W V hV) _ = _
  rw [Scheme.Hom.map_appLE]
  rw [← Scheme.Hom.appLE_map π le_rfl
    (homOfLE (hV.trans ((Opens.map (π).base).map (homOfLE hi)).le)).op]
  change ThreeChartLineSheaf.res _ _ ((π).appLE _ _ le_rfl _) = _
  erw [gradedMap_positive_ratio G H f hf x hx]
  rfl

private theorem gradedMap_positive_transition :
    ThreeChartLineSheaf.TransitionCompatible π (coordinateOpen G x)
      (positiveUnit G x hx) (positiveUnit H yₚ hyₚ) := by
  intro i j
  let W := coordinateOpen G x i ⊓ coordinateOpen G x j
  have h := gradedMap_positive_ratioOn G H f hf x hx W (π ⁻¹ᵁ W) le_rfl j i inf_le_right
  rw [Scheme.Hom.appLE_eq_app] at h
  exact h

include hf in
/-- The mapped tuple covers under the same actual projective morphism. -/
theorem gradedMap_positiveCover (hCover : iSup (coordinateOpen G x) = ⊤) :
    iSup (coordinateOpen H (fun j : Fin 3 => f (x j))) = ⊤ := by
  apply top_unique
  intro p _
  have hp : π p ∈ iSup (coordinateOpen G x) := by
    rw [hCover]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hp
  apply Opens.mem_iSup.mpr
  refine ⟨j, ?_⟩
  change p ∈ Proj.basicOpen H (f (x j))
  rw [← Proj.map_preimage_basicOpen f hf (x j)]
  exact hj

/-- The positive line pullback isomorphism on the actual graded morphism. -/
def gradedMap_positivePullbackIso
    (hCover : (⨆ i, coordinateOpen H yₚ i) = ⊤) :
    (Scheme.Modules.pullback π).obj (positiveSheaf G x hx) ≅
      positiveSheaf H yₚ hyₚ := by
  let h := gradedMap_positive_transition G H f hf x hx
  let α := ThreeChartLineSheaf.pullbackComparison π (coordinateOpen G x)
      (positiveUnit G x hx) (positiveUnit H yₚ hyₚ) h
  have : IsIso α := ThreeChartLineSheaf.pullbackComparison_isIso π (coordinateOpen G x)
    (positiveUnit G x hx) (positiveUnit H yₚ hyₚ) h
    (positiveUnit_cocycle G x hx) (positiveUnit_cocycle H yₚ hyₚ) hCover
  exact asIso α

/-- The coefficient map takes the actual homogeneous section to the section
with the pulled homogeneous coefficient on every original chart. -/
theorem gradedMap_positive_coordinate (k : Fin 3) :
    ((ThreeChartLineSheaf.coefficientPushforward π (coordinateOpen G x)
      (positiveUnit G x hx) (positiveUnit H yₚ hyₚ)
      (gradedMap_positive_transition G H f hf x hx)).app ⊤)
      (homogeneousSection G x hx k) = homogeneousSection H yₚ hyₚ k := by
  apply Subtype.ext
  funext i
  change (π).app (⊤ ⊓ coordinateOpen G x i)
    (ratioOn G x hx (⊤ ⊓ coordinateOpen G x i) i k inf_le_right) =
      ratioOn H yₚ hyₚ (⊤ ⊓ coordinateOpen H yₚ i) i k inf_le_right
  let W := ⊤ ⊓ coordinateOpen G x i
  have h := gradedMap_positive_ratioOn G H f hf x hx W (π ⁻¹ᵁ W) le_rfl i k inf_le_right
  rw [Scheme.Hom.appLE_eq_app] at h
  exact h

end WP.Geometry.ProjectiveConicO1
