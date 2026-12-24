import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalChartData
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoAttachmentPointCoordinates

/-! The genuine exceptional standard chart has precisely its two original singular points
and the four original corresponding conductor branches, with their actual projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev J := cartesianStableFamily F y
private abbrev X := (J F y).prestable.curve
private abbrev q := (J F y).prestable.projection
private abbrev t := pullback.fst F.prestable.projection y

variable [IsReduced (X F y)] [IsNoetherian (X F y)] [IsProper (q F y)]
    {m n : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))
    (e : Fin (n + 1) ≃ IrreducibleComponent (X F y)) (j : Fin (n + 1))
    (D : ActualForgetOnlyMarkExceptionalChartData F y O A e j)

private abbrev normalize := (actualGenericStalkCoproductMap (X F y)).fromNormalization
private abbrev singι := actualNodalSingularι (q F y)
private abbrev a := pullback.fst (normalize F y) (singι F y)
private abbrev b := pullback.snd (normalize F y) (singι F y)
private abbrev W (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev U : (X F y).Opens := actualZariskiLinePowerSections_nonvanishing (W F y O)
  (u F y O A) D.sectionPower
private abbrev singularOpen := (singι F y) ⁻¹ᵁ U F y O A e j D
private abbrev branchesOpen := (a F y ≫ normalize F y) ⁻¹ᵁ U F y O A e j D

private theorem branches_preimage_eq :
    branchesOpen F y O A e j D = (b F y) ⁻¹ᵁ singularOpen F y O A e j D := by
  change (a F y ≫ normalize F y) ⁻¹ᵁ _ = _
  rw [pullback.condition]
  rfl

/-- Projection of a branch in the actual exceptional chart to its original singular point. -/
abbrev actualForgetOnlyMarkExceptionalConductorBranchProjection := (b F y).resLE
  (singularOpen F y O A e j D) (branchesOpen F y O A e j D)
  (branches_preimage_eq F y O A e j D).le

private abbrev φ := actualForgetOnlyMarkExceptionalConductorBranchProjection F y O A e j D

private theorem leftSingular_mem : b F y D.exceptional₀ ∈ singularOpen F y O A e j D := by
  change b F y D.exceptional₀ ∈ singι F y ⁻¹' (U F y O A e j D : Set (X F y))
  rw [D.singular]
  exact Set.mem_insert _ _

private theorem rightSingular_mem : b F y D.exceptional₁ ∈ singularOpen F y O A e j D := by
  change b F y D.exceptional₁ ∈ singι F y ⁻¹' (U F y O A e j D : Set (X F y))
  rw [D.singular]
  exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

private abbrev origin₀ : (singularOpen F y O A e j D).toScheme :=
  ⟨b F y D.exceptional₀, leftSingular_mem F y O A e j D⟩
private abbrev origin₁ : (singularOpen F y O A e j D).toScheme :=
  ⟨b F y D.exceptional₁, rightSingular_mem F y O A e j D⟩

private def singularCoordinates : Fin 2 ≃ (singularOpen F y O A e j D).toScheme :=
  actualTwoAttachmentPointEquiv (origin₀ F y O A e j D) (origin₁ F y O A e j D)
    (fun h => D.distinct (congrArg Subtype.val h)) fun x => by
      have hx : x.val ∈ singι F y ⁻¹' (U F y O A e j D : Set (X F y)) := x.property
      rw [D.singular, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      exact hx.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

private theorem belongs_of_branch (x : actualNodalNormalizedConductor (q F y))
    (hx : b F y x ∈ singularOpen F y O A e j D) : x ∈ branchesOpen F y O A e j D := by
  rw [branches_preimage_eq]
  exact hx

private theorem leftRetained_value : b F y D.retained₀ = b F y D.exceptional₀ := by
  have h : D.retained₀ ∈ (b F y) ⁻¹' {b F y D.exceptional₀} := by
    rw [D.fibre₀]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  exact h

private theorem rightRetained_value : b F y D.retained₁ = b F y D.exceptional₁ := by
  have h : D.retained₁ ∈ (b F y) ⁻¹' {b F y D.exceptional₁} := by
    rw [D.fibre₁]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  exact h

private def exceptionalPoints (i : Fin 2) : (branchesOpen F y O A e j D).toScheme :=
  if i = 0 then
    ⟨D.exceptional₀, belongs_of_branch F y O A e j D _ (leftSingular_mem F y O A e j D)⟩
  else ⟨D.exceptional₁, belongs_of_branch F y O A e j D _ (rightSingular_mem F y O A e j D)⟩

private def retainedPoints (i : Fin 2) : (branchesOpen F y O A e j D).toScheme :=
  if i = 0 then
    ⟨D.retained₀, belongs_of_branch F y O A e j D _
      ((leftRetained_value F y O A e j D).symm ▸ leftSingular_mem F y O A e j D)⟩
  else ⟨D.retained₁, belongs_of_branch F y O A e j D _
    ((rightRetained_value F y O A e j D).symm ▸ rightSingular_mem F y O A e j D)⟩

private theorem exceptional_projection (i : Fin 2) :
    φ F y O A e j D (exceptionalPoints F y O A e j D i) = singularCoordinates F y O A e j D i := by
  fin_cases i <;> apply Subtype.ext <;> rw [Scheme.Hom.coe_resLE_apply] <;> rfl

private theorem retained_projection (i : Fin 2) :
    φ F y O A e j D (retainedPoints F y O A e j D i) = singularCoordinates F y O A e j D i := by
  fin_cases i
  · apply Subtype.ext
    rw [Scheme.Hom.coe_resLE_apply]
    exact leftRetained_value F y O A e j D
  · apply Subtype.ext
    rw [Scheme.Hom.coe_resLE_apply]
    exact rightRetained_value F y O A e j D

private theorem points_distinct (i : Fin 2) :
    exceptionalPoints F y O A e j D i ≠ retainedPoints F y O A e j D i := by
  intro h
  have he := congrArg Subtype.val h
  fin_cases i
  · apply D.retained₀_not_exceptional
    change D.exceptional₀ = D.retained₀ at he
    rw [← he, D.exceptionalBranches]
    exact Set.mem_insert _ _
  · apply D.retained₁_not_exceptional
    change D.exceptional₁ = D.retained₁ at he
    rw [← he, D.exceptionalBranches]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

private theorem branches_exhaust (i : Fin 2) (x : (branchesOpen F y O A e j D).toScheme)
    (hx : φ F y O A e j D x = singularCoordinates F y O A e j D i) :
    x = exceptionalPoints F y O A e j D i ∨ x = retainedPoints F y O A e j D i := by
  have he := congrArg Subtype.val hx
  rw [Scheme.Hom.coe_resLE_apply] at he
  fin_cases i
  · change b F y x.val = b F y D.exceptional₀ at he
    have h : x.val ∈ (b F y) ⁻¹' {b F y D.exceptional₀} := he
    rw [D.fibre₀, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    exact h.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  · change b F y x.val = b F y D.exceptional₁ at he
    have h : x.val ∈ (b F y) ⁻¹' {b F y D.exceptional₁} := he
    rw [D.fibre₁, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    exact h.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)

/-- The actual original singular points in the exceptional chart. -/
abbrev actualForgetOnlyMarkExceptionalSingularCoordinates := singularCoordinates F y O A e j D

/-- The actual branch point pairs, ordered exceptional then retained over each original node. -/
def actualForgetOnlyMarkExceptionalBranchCoordinates :
    Fin 2 × Fin 2 ≃ (branchesOpen F y O A e j D).toScheme :=
  actualTwoAttachmentBranchEquiv (φ F y O A e j D) (singularCoordinates F y O A e j D)
    (exceptionalPoints F y O A e j D) (retainedPoints F y O A e j D)
    (points_distinct F y O A e j D) (exceptional_projection F y O A e j D)
    (retained_projection F y O A e j D) (branches_exhaust F y O A e j D)

/-- With the original branch indexing, both branches map to their common original node. -/
theorem actualForgetOnlyMarkExceptionalBranchCoordinates_over (i k : Fin 2) :
    φ F y O A e j D (actualForgetOnlyMarkExceptionalBranchCoordinates F y O A e j D (i, k)) =
      actualForgetOnlyMarkExceptionalSingularCoordinates F y O A e j D i :=
  actualTwoAttachmentBranchEquiv_over (φ F y O A e j D) (singularCoordinates F y O A e j D)
    (exceptionalPoints F y O A e j D) (retainedPoints F y O A e j D)
    (points_distinct F y O A e j D) (exceptional_projection F y O A e j D)
    (retained_projection F y O A e j D) (branches_exhaust F y O A e j D) i k

/-- The first original branch over each attachment is on the exceptional component. -/
theorem actualForgetOnlyMarkExceptionalBranchCoordinates_exceptional (i : Fin 2) :
    a F y (actualForgetOnlyMarkExceptionalBranchCoordinates F y O A e j D (i, 0)).val ∈
      Set.range (actualNormalizationComponentι (q F y) e j) := by
  have hBranches : (a F y) ⁻¹' Set.range (actualNormalizationComponentι (q F y) e j) =
      {D.exceptional₀, D.exceptional₁} := D.exceptionalBranches
  fin_cases i
  · change D.exceptional₀ ∈ (a F y) ⁻¹'
      Set.range (actualNormalizationComponentι (q F y) e j)
    rw [hBranches]
    exact Set.mem_insert _ _
  · change D.exceptional₁ ∈ (a F y) ⁻¹'
      Set.range (actualNormalizationComponentι (q F y) e j)
    rw [hBranches]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

/-- The second original branch over each attachment lies in the retained normalization. -/
theorem actualForgetOnlyMarkExceptionalBranchCoordinates_retained (i : Fin 2) :
    a F y (actualForgetOnlyMarkExceptionalBranchCoordinates F y O A e j D (i, 1)).val ∉
      Set.range (actualNormalizationComponentι (q F y) e j) := by
  fin_cases i
  · exact D.retained₀_not_exceptional
  · exact D.retained₁_not_exceptional

end WP.AlgebraicGeometry.MarkedCurves
