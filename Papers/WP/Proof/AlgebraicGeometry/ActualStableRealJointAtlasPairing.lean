import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTautologicalIndependence
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPairingIdentity

/-! Arbitrary compatible presentations compute the actual mixed integrals. -/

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


open AtlasUnion Pieces WP.External
variable {ι : Type} {Y : ι → Family g n} [∀ i, LocallyOfFiniteType (Y i).ground]
  {P : Pieces Y (WP.dimension g n)} (R : P.Pairs) (hY : StableMarkedFamilyOver.chartAtlas Y)
  {N : ℕ} (U : P.FiniteCover N) {A : DetFrames P}
  (t : LogConnection R A) (a : Connections R)

include hY hr

theorem actual_pairing (p : Test n) (hp : Natural p) :
    actualIntegral hr (@p _ (ring hr) (kappa₁ hr) (marked hr)) = pairing R U t a p := by
  let _ := finiteType hr
  let _ := actual_compact hr
  exact pairing_eq (comparisons hr) R (atlas hr) hY hr (compactCover (comparisons hr)) U
    (logarithmicConnection hr) t (connections hr) a p hp

theorem actualMixed_atlas (m : ℕ) (e : Fin n → ℕ) :
    actualMixed hr m e = pairing R U t a (AtlasUnion.monomial m e) :=
  actual_pairing hr R hY U t a _ (monomial_natural m e)

theorem on_atlas (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D)
    (p : Test n) (hp : Natural p) :
    (D g n).integral (p _ (D g n).kappa₁ (D g n).psi) = pairing R U t a p := by
  obtain ⟨w, c, e⟩ := H g n hr
  rw [e]
  exact actual_pairing hr R hY U t a p hp


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
