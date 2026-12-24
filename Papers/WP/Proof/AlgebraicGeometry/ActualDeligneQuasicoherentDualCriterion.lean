import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalHomLaurentDual

/-! A Serre vanishing criterion on a prestable field curve for arbitrary
quasicoherent modules, including ideals supported at nodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

variable {K : Type} [Field K]
open WP.Geometry.ModuleHomSheaf WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

variable {X : Scheme.{0}} [X.IsSeparated] [CharZero K] [IsReduced X]

set_option maxHeartbeats 1100000 in
-- The Laurent description of canonical morphisms works without local frames on N.
theorem dual_criterion [IsAlgClosed K] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (P : PrestableFieldFibre q g)
    (C : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (N : X.Modules) [N.IsQuasicoherent]
    (h : Subsingleton (HomSection X N (actualCanonicalModuleAtlasLine C) ⊤)) :
    Subsingleton (actualNativeAffineModuleCohomology q N 1) := by
  obtain ⟨p, hq, hFin, hFlat, hOpen⟩ :=
    exists_actualNodalFiniteFlatProjection_fixedChartMonicCover q P
  let : IsFinite p := hFin
  let : Flat p := hFlat
  subst q
  have hC (i : Bool) (x : X) (hx : x ∈ p ⁻¹ᵁ (linePolynomialChart K i).opensRange) :
      ∃ A : ActualProjectiveLineFixedChartMonicPresentation p i, p x ∈ A.val.openSet := by
    have hi := hOpen i
    change (⨆ A : ActualProjectiveLineFixedChartMonicPresentation p i, A.val.openSet) =
      (linePolynomialChart K i).opensRange at hi
    change p x ∈ (linePolynomialChart K i).opensRange at hx
    rw [← hi] at hx
    exact Opens.mem_iSup.mp hx
  let E := actualCanonicalGlobalHomSectionsEquivRegularLaurentDual p C N hC
  apply residue_vanishing p N
  refine ⟨fun a b => ?_⟩
  apply E.symm.injective
  exact h.elim _ _

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
