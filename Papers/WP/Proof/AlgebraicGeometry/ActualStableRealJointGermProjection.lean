import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointAtlasPairing
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLogProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSigned

/-! The three forgetful identities using only arrow germs.
The geometry required here is independent of both the test exponents and the numerical theory. -/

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


open WP.External
open Pieces Forget.Descent
open Collision (stable_succ)

def GermForgetful (g n : ℕ) : Prop :=
  ∃ (ι κ : Type) (Y : ι → Family g n) (Z : κ → Family g (n + 1))
    (_ : ∀ i, LocallyOfFiniteType (Y i).ground) (_ : ∀ j, LocallyOfFiniteType (Z j).ground)
    (P : Pieces Y (WP.dimension g n)) (Q : Pieces Z (WP.dimension g (n + 1)))
    (R : P.Pairs) (S : Q.Pairs) (F : MarkedMap S R)
    (N M : ℕ) (U : P.FiniteCover N) (V : Q.FiniteCover M)
    (a : AtlasUnion.Connections R) (b : AtlasUnion.Connections S) (_ : Divisors F)
    (A : DetFrames P) (B : DetFrames Q) (t : AtlasUnion.LogConnection R A)
    (_ : AtlasUnion.LogConnection S B) (_ : LogIso F A B),
    StableMarkedFamilyOver.chartAtlas Y ∧ StableMarkedFamilyOver.chartAtlas Z ∧
    (∀ i, HasDegree F U V (exceptionConnection a b F i) 1) ∧
    HasDegree F U V (b 0) (2 * (g : ℝ) - 2 + n) ∧ SquareTest F U V b t


theorem germ_pairings (g : ℕ) (d : List ℤ) (h : WP.Stable g d.length)
    (f : GermForgetful g d.length) :
    geometricPsi g (0 :: d) = ∑ j ∈ Finset.range d.length, geometricPsi g (d.set j (d[j]! - 1)) ∧
    geometricPsi g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi g d := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, F, _, _, U, V, a, b, E, _, _, _, _, _,
    hY, hZ, hs, hd, _⟩ := f
  exact ⟨geometric_string d F U V a b E hY hZ h hs, geometric_dilaton d F U V a b E hY hZ h hd⟩

variable (D : ∀ g n, DMClasses.{0} g n) (H : OnJointAtlas D)

include hr H in
theorem GermForgetful.integral (h : GermForgetful g n) (m : ℕ) (d : Fin n → ℕ) :
    let C := D g (n + 1)
    mixedIntegral (D g n) (m + 1) d =
      C.integral ((C.kappa₁ - C.psi 0) ^ m * (C.psi 0 ^ 2 * ∏ i : Fin n, C.psi i.succ ^ d i)) := by
  obtain ⟨_, _, _, _, _, _, _, _, R, S, F, _, _, U, V, a, b, E, _, _, t, w, L,
    hY, hZ, _, _, hsq⟩ := h
  exact (on_atlas hr R hY U t a D H _ (AtlasUnion.monomial_natural (m + 1) d)).trans
    ((log_projection F U V a b t w E hr L hsq m d).trans
      (on_atlas (stable_succ hr) S hZ V w b D H _ (AtlasUnion.inserted_natural m d)).symm)

include H in
theorem projection_of_germs (h : ∀ g n, WP.Stable g n → GermForgetful g n) :
    TopPairing.KappaProjection D := by
  intro g m d hs _
  exact GermForgetful.integral hs D H (h g d.length hs) m (fun i => d[i])


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
