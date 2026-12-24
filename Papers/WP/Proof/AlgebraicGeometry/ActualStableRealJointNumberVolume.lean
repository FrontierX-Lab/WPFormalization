import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberAgree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberThetaStep

/-! The actual labelled Weil–Petersson masses agree with the numerical volume model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical

open Finset

open Leading MeasureTheory WP.V5.GenuineChildCut

theorem volume (P : WP.PsiTheory) {g n : ℕ} (hn : 0 < n) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = WP.boundaryVolumeModel P g n L :=
  all_faces law P hn hs L hL

theorem mass (P : WP.PsiTheory) {g n : ℕ} (hn : 0 < n) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    actualWPModuliMeasure g n L Set.univ = ENNReal.ofReal (WP.boundaryVolumeModel P g n L) := by
  rw [← volume P hn hs L hL,ENNReal.ofReal_toReal (actualWPModuliMeasure_finite g n L hs hL)]

theorem stable_mass (P : WP.PsiTheory) {g n : ℕ} (hn : 0 < n) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    actualWPStableMeasure g n hs L hL Set.univ =
      ENNReal.ofReal (WP.boundaryVolumeModel P g n L) :=
  (Leading.Fixed.measure_volume ⟨g,n,hs,L,hL⟩).trans (mass P hn hs L hL)

theorem cusp (P : WP.PsiTheory) {g n : ℕ} (hn : 0 < n) (hs : WP.Stable g n) :
    measuredCusp g n = WP.volumeModel P g n :=
  (volume P hn hs _ (fun _ => le_rfl)).trans (WP.Geometry.boundaryVolumeModel_zero P g n)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Numerical
