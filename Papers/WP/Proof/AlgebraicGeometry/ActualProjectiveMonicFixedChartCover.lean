import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMonicStandardChartDual

/-! Choose the actual monogenic cover separately inside each of the
two fixed original affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev U (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange

/-- Actual monic presentations inside one specified original chart. -/
abbrev ActualProjectiveLineFixedChartMonicPresentation (E : X ⟶ projectiveLine K) (i : Bool) :=
  {C : ActualProjectiveLineMonicPresentation E // C.chart = i}

set_option maxHeartbeats 1100000 in
-- Preserve the selected Boolean chart when transporting the original principal tensor.
private theorem exists_fixedChart_at_closedPoint (E : X ⟶ projectiveLine K) [IsFinite E]
    (i : Bool) (y : projectiveLine K) (hy : y ∈ U K i)
    (h : ActualProjectionMonicPrincipalAt E i y hy) :
    ∃ C : ActualProjectiveLineFixedChartMonicPresentation E i, y ∈ C.val.openSet := by
  let hU : IsAffineOpen (U K i) := isAffineOpen_opensRange (linePolynomialChart K i)
  let : Algebra Γ(projectiveLine K, U K i) Γ(X, E ⁻¹ᵁ U K i) := (E.app (U K i)).hom.toAlgebra
  obtain ⟨r, hr, p, hp, ⟨e⟩⟩ := h
  let := actualFinitePrincipalOpenAlgebra E (U K i) hU r
  let e' := actualFinitePrincipalOpenTensorEquiv E (U K i) hU r
  exact ⟨⟨⟨i, r, p, hp, e.trans e'⟩, rfl⟩,
    mem_actualAffineBasicOpen_of_residue_ne_zero (U K i) y hy r hr⟩

/-- A single genuine original projection has separate monogenic covers
of the two fixed original standard charts. -/
theorem exists_actualNodalFiniteFlatProjection_fixedChartMonicCover
    [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsReduced X] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧
      IsFinite E ∧ Flat E ∧ ∀ i : Bool,
        (⨆ C : ActualProjectiveLineFixedChartMonicPresentation E i, C.val.openSet) = U K i := by
  obtain ⟨E, hE, hFinite, hFlat, hLocal⟩ :=
    exists_actualNodalFiniteFlatProjection_monogenicPrincipalOpens q F
  let : IsFinite E := hFinite
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : JacobsonSpace ↥(projectiveLine K) :=
    LocallyOfFiniteType.jacobsonSpace (lineStructureMorphism K)
  refine ⟨E, hE, hFinite, hFlat, fun i => ?_⟩
  let W := ⨆ C : ActualProjectiveLineFixedChartMonicPresentation E i, C.val.openSet
  apply le_antisymm
  · apply iSup_le
    intro C
    have h : C.val.openSet ≤ U K C.val.chart :=
      (projectiveLine K).basicOpen_le C.val.coefficient
    exact h.trans (le_of_eq (congrArg (U K) C.property))
  · intro x hx
    by_contra hn
    have hNonempty : ((U K i : Set (projectiveLine K)) ∩ (W : Set (projectiveLine K))ᶜ).Nonempty :=
      ⟨x, hx, hn⟩
    have hLoc := (U K i).2.isLocallyClosed.inter W.2.isClosed_compl.isLocallyClosed
    obtain ⟨y, ⟨hy, hy'⟩, hClosed⟩ := nonempty_inter_closedPoints hNonempty hLoc
    obtain ⟨C, hC⟩ := exists_fixedChart_at_closedPoint E i y hy (hLocal i y hy hClosed)
    exact hy' (Opens.mem_iSup.mpr ⟨C, hC⟩)

end WP.AlgebraicGeometry.MarkedCurves
