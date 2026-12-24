import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNodeNormal

/-! Normality at every point of a target built by splitting marked sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open WP.AlgebraicGeometry.UniversalSmoothing
open SepTree SepTree.AxisChart
variable {R : Type} [CommRing R] {S D : Scheme.{0}}
local notation "V" => Spec (CommRingCat.of R)

private theorem normal_point (j : S ⟶ D) [IsOpenImmersion j] (z : S) :
    IsIntegrallyClosed (S.presheaf.stalk z) ↔
      IsIntegrallyClosed (D.presheaf.stalk (j z)) := by
  let e := (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv
  exact ⟨fun _ => .of_equiv e.symm, fun _ => .of_equiv e⟩

private theorem normal_spec (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (x : Spec (CommRingCat.of A)) :
    IsIntegrallyClosed ((Spec (CommRingCat.of A)).presheaf.stalk x) := by
  have : IsIntegrallyClosed (Localization.AtPrime x.asIdeal) :=
    isIntegrallyClosed_of_isLocalization _ x.asIdeal.primeCompl
      x.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso _ x).symm.commRingCatIsoToRingEquiv

variable [IsDomain R] [IsIntegrallyClosed R] [Algebra ℂ R]

set_option maxHeartbeats 1250000 in
-- Identify the two polynomial charts and the node smoothing in the actual conic cover.
theorem conic_normal {d : R} (hd : d ≠ 0) (x : conic d) :
    IsIntegrallyClosed ((conic d).presheaf.stalk x) := by
  let ρ := parameter d
  obtain ⟨i, z, rfl⟩ := (BaseChange.chartCover ℂ R ρ).exists_eq x
  apply (normal_point _ z).mp
  change Fin 3 at i
  fin_cases i
  · exact normal_spec (Polynomial R) z
  · exact normal_spec (Polynomial R) z
  · let A := BaseChange.AffineQuotient ℂ R ρ
    have h : BaseChange.scalarValue ℂ R ρ ≠ 0 := by
      change Polynomial.eval₂ (algebraMap ℂ R) d Polynomial.X ≠ 0
      rwa [Polynomial.eval₂_X]
    have : IsDomain A := node_domain _ h
    have : IsIntegrallyClosed A := node_normal _ h
    exact normal_spec A z

theorem target_stalks {p : D ⟶ V} (h : Charts p) (x : D) :
    IsIntegrallyClosed (D.presheaf.stalk x) := by
  obtain ⟨T, j, z, d, v, rfl, hd, _, _, _⟩ := h x
  exact (normal_point j z).mp ((normal_point v z).mpr (conic_normal hd _))


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
