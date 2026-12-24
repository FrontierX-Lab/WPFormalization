import Papers.WP.Proof.AlgebraicGeometry.StableUnpointedUniversalDiagonalMark
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedCotangentCharts

/-! The intrinsic marked cotangent on the original universal diagonal expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated]
  {g : ℕ} (F : StableMarkedCurveFamily S g 0)

private abbrev C := F.prestable.curve
private abbrev W := pullback F.prestable.projection F.prestable.projection
private abbrev σ := pullback.diagonal F.prestable.projection
private abbrev A (U : (W F).affineOpens) := Γ(W F, U.val)
private abbrev I (U : (W F).affineOpens) := (σ F).ker.ideal U

variable {J : Type} (U : J → (W F).affineOpens)
  (hU : ∀ y : C F, ∃ i, σ F y ∈ (U i).val)
  (E : ∀ i, IdealDualCoefficientCokernel (I F (U i)) ≃ₗ[A F (U i) ⧸ I F (U i)]
    A F (U i) ⧸ I F (U i))

private abbrev Y := stableUnpointedUniversalDiagonalProj F
private abbrev μ := stableUnpointedUniversalDiagonalMark F U hU E
private abbrev q := stableUnpointedUniversalDiagonalProj_toNewPoint F

/-- The actual universal mark is closed in the proper diagonal expansion. -/
theorem stableUnpointedUniversalDiagonalMark_isClosedImmersion : IsClosedImmersion (μ F U hU E) := by
  have := stableUnpointedUniversalDiagonalProj_toNewPoint_isProper F
  let : IsClosedImmersion (μ F U hU E ≫ q F) := by
    rw [stableUnpointedUniversalDiagonalMark_section]
    infer_instance
  exact IsClosedImmersion.of_comp (μ F U hU E) (q F)

/-- The intrinsic candidate tautological cotangent is the ordinary conormal
of the actual section in the actual universal one-point expansion. -/
def stableUnpointedUniversalDiagonalCotangent : (C F).Modules :=
  conormal (μ F U hU E)

/-- An actual open chart through the new mark computes the same intrinsic
cotangent sheaf, with the same original base of marked points. -/
def stableUnpointedUniversalDiagonalCotangent_openChartIso
    {T : Scheme.{0}} (j : T ⟶ Y F) [IsOpenImmersion j] (s : C F ⟶ T)
    (hs : s ≫ j = μ F U hU E) : stableUnpointedUniversalDiagonalCotangent F U hU E ≅ conormal s := by
  let p := q F
  let m := μ F U hU E
  have hm : m ≫ p = 𝟙 (C F) := stableUnpointedUniversalDiagonalMark_section F U hU E
  have hs' : s ≫ (j ≫ p) = 𝟙 (C F) := by rw [← Category.assoc, hs, hm]
  let := stableUnpointedUniversalDiagonalMark_isClosedImmersion F U hU E
  let : IsClosedImmersion (s ≫ j) := hs.symm ▸ inferInstanceAs (IsClosedImmersion m)
  let : IsClosedImmersion s := IsClosedImmersion.of_comp s j
  have h : s ≫ j = 𝟙 (C F) ≫ m := hs.trans (Category.id_comp _).symm
  have hPb : IsPullback s (𝟙 (C F)) j m :=
    BaseChange.sectionChart_isPullback p m hm (j ≫ p) s hs' (𝟙 _) j
      (Category.comp_id _).symm h
  let a := conormalMap m s j (𝟙 _) h
  let : IsIso a := BaseChange.openConormalMap_isIso _ _ _ _ h hPb
  exact ((Scheme.Modules.pullbackId _).app (conormal m)).symm ≪≫ asIso a

end WP.AlgebraicGeometry.MarkedCurves
