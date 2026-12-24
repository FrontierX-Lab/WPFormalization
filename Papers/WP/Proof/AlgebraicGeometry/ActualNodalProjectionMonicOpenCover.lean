import Papers.WP.Proof.AlgebraicGeometry.ActualFinitePrincipalOpenTensor

/-! The original finite flat nodal projection is monogenic on a true
open cover of the whole original projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- A literal monic presentation of the original section algebra above
a principal open in one of the original affine line charts. -/
structure ActualProjectiveLineMonicPresentation (E : X ⟶ projectiveLine K) where
  chart : Bool
  coefficient : Γ(projectiveLine K, (linePolynomialChart K chart).opensRange)
  polynomial : (Localization.Away coefficient)[X]
  monic : polynomial.Monic
  comparison :
    let U := (linePolynomialChart K chart).opensRange
    letI := actualFinitePrincipalOpenAlgebra E U
      (isAffineOpen_opensRange (linePolynomialChart K chart)) coefficient
    AdjoinRoot polynomial ≃ₐ[Localization.Away coefficient]
      Γ(X, E ⁻¹ᵁ (projectiveLine K).basicOpen coefficient)

/-- The original affine open specified by this presentation. -/
def ActualProjectiveLineMonicPresentation.openSet {E : X ⟶ projectiveLine K}
    (C : ActualProjectiveLineMonicPresentation E) : (projectiveLine K).Opens :=
  (projectiveLine K).basicOpen C.coefficient

set_option maxHeartbeats 1800000 in
-- Pass the original monic tensor computation to the actual principal-open section ring.
/-- A monic presentation computed at the given closed point is an
actual monic presentation of a genuine original open containing it. -/
theorem actualProjectiveLineMonicPresentation_at_closedPoint (E : X ⟶ projectiveLine K)
    [IsFinite E] (i : Bool) (y : projectiveLine K)
    (hy : y ∈ (linePolynomialChart K i).opensRange)
    (h : ActualProjectionMonicPrincipalAt E i y hy) :
    ∃ C : ActualProjectiveLineMonicPresentation E, y ∈ C.openSet := by
  let U := (linePolynomialChart K i).opensRange
  have hU : IsAffineOpen U := isAffineOpen_opensRange (linePolynomialChart K i)
  let : Algebra Γ(projectiveLine K, U) Γ(X, E ⁻¹ᵁ U) := (E.app U).hom.toAlgebra
  obtain ⟨r, hr, p, hp, ⟨e⟩⟩ := h
  let := actualFinitePrincipalOpenAlgebra E U hU r
  let e' := actualFinitePrincipalOpenTensorEquiv E U hU r
  exact ⟨⟨i, r, p, hp, e.trans e'⟩, mem_actualAffineBasicOpen_of_residue_ne_zero U y hy r hr⟩

set_option maxHeartbeats 1700000 in
-- The actual opens covering all closed points cover the whole Jacobson projective line.
/-- A single genuine finite flat projection of the original nodal curve
has an actual monic principal-open cover of the whole original target. -/
theorem exists_actualNodalFiniteFlatProjection_monicOpenCover
    [IsAlgClosed K] [CharZero K] [IsReduced X] {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧ Flat E ∧
      ⨆ C : ActualProjectiveLineMonicPresentation E, C.openSet = ⊤ := by
  obtain ⟨E, hE, hFinite, hFlat, hLocal⟩ :=
    exists_actualNodalFiniteFlatProjection_monogenicPrincipalOpens q F
  let : IsFinite E := hFinite
  let p := lineStructureMorphism K
  let : IsProper p := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : JacobsonSpace ↥(projectiveLine K) := LocallyOfFiniteType.jacobsonSpace p
  let U (i : Bool) := (linePolynomialChart K i).opensRange
  have hCover : iSup U = ⊤ := (lineTwoChartCover K).iSup_opensRange
  let W : (projectiveLine K).Opens := ⨆ C : ActualProjectiveLineMonicPresentation E, C.openSet
  have hClosed (x : projectiveLine K) (hx : IsClosed ({x} : Set (projectiveLine K))) : x ∈ W := by
    have hX : x ∈ iSup U := hCover.symm ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hX
    obtain ⟨C, hC⟩ := actualProjectiveLineMonicPresentation_at_closedPoint E i x hi
      (hLocal i x hi hx)
    exact Opens.mem_iSup.mpr ⟨C,hC⟩
  refine ⟨E, hE, hFinite, hFlat, top_unique fun y _ => ?_⟩
  by_contra hy
  have hN : ((W : Set (projectiveLine K))ᶜ).Nonempty := ⟨y,hy⟩
  obtain ⟨z, hz, hzClosed⟩ := nonempty_inter_closedPoints hN W.2.isClosed_compl.isLocallyClosed
  exact hz (hClosed z hzClosed)

end WP.AlgebraicGeometry.MarkedCurves
