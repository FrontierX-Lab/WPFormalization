import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSymplecticComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLateralCondition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointComparisonInputs

/-! Connect twist contractions and the lateral curvature test to the joint atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open WP.External MeasureTheory WP.V5.GenuineChildCut



structure LocalInputs : Prop where
  frames : ∀ g n, ∀ h : WP.Stable g n, Drop.positiveLateral h
  divisor : ∀ (g : ℕ) (m : ℤ) (d : List ℤ),
    2 ≤ g → 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    let L := (m + 1) :: d
    12 * (geometricPsi g (1 :: 0 :: L) - Clutch.Separating.oriented g L) =
      geometricPsi (g - 1) (List.replicate 4 0 ++ L)
  charts : ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i),
    0 < WP.dimension g n → Physical.SymplecticComparison hs L hL


theorem LocalInputs.comparison (H : LocalInputs) : ComparisonInputs where
  frames r s h := Drop.frames_of_lateral h (H.frames r s h)
  divisor := H.divisor
  charts r s L h hL hd := Physical.of_symplectic h L hL (H.charts r s L h hL hd)

theorem physical_common (H : LocalInputs) :
    ∃ (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{0,0} P),
      P.psi = geometricPsi ∧ OnJointAtlas G.classes ∧ G.Moduli = actualWPModuli ∧
      (∀ r s L, HEq (G.wpMeasure r s L) (actualWPModuliMeasure r s L)) ∧
      ∀ (r s : ℕ) (h : WP.Stable r s),
        (∀ (m : ℕ) (d : Fin s → ℕ), mixedIntegral (G.classes r s) m d = actualMixed h m d) ∧
        ∀ (L : Fin s → ℝ) (hL : ∀ i, 0 ≤ L i),
          wpVolume G r s L = (actualWPStableMeasure r s h L hL Set.univ).toReal := by
  let R := H.comparison
  refine ⟨R.theory,R.geometry,R.psi,?_,rfl,fun _ _ _ => HEq.rfl,fun r s h => ⟨?_,?_⟩⟩
  · exact physical_atlas (Physical.positive R.charts).all
  · exact fun m d => R.mixed h m d
  exact fun L hL => R.volume L h hL


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
