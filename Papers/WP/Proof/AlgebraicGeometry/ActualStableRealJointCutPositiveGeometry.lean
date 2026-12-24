import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGeometryLaw
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Uniform low genus comparison and exact remaining inputs for the full measured formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

theorem low_model (P : WP.PsiTheory) {g n : ℕ} (hg : g ≤ 1) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = WP.boundaryVolumeModel P g n L :=
  (low_volume hg hs L hL).trans (low_value P hg hs L)

theorem low_cusps (P : WP.PsiTheory) {g n : ℕ} (hg : g ≤ 1) (hs : WP.Stable g n) :
    measuredCusp g n = volumeModel P g n :=
  (low_model P hg hs _ (fun _ => le_rfl)).trans (WP.Geometry.boundaryVolumeModel_zero P g n)

theorem volume_iff_boundary :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      Descendant.PrimitiveBoundary ∧ ClosedPairing := by
  rw [comparison_iff,and_iff_right cusps,positive_iff_primitive]

theorem volume_iff_descendants (P : WP.PsiTheory) :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      geometricPsi = P.psi ∧ ClosedPairing := by
  rw [volume_iff_boundary]
  apply and_congr_left
  intro _
  constructor
  · exact fun b => (positive_iff_primitive.mpr b).signed_eq P
  intro h g m d hg hm hd _
  dsimp only
  rw [h]
  apply Descendant.numerical_boundary P g hg
  intro i hi
  rcases List.mem_cons.mp hi with rfl|h'
  · omega
  exact (hd _ h').1

theorem labelled_of_boundary (b : Descendant.PrimitiveBoundary)
    {g n : ℕ} (hn : 0 < n) (hs : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L :=
  (positive_iff_primitive.mpr b).labelled cusps hn hs L hL

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
