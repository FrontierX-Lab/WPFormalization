import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSignedForgetful

/-! Both forgetful recursions from relative degrees on the same two presentations.
The covers and the connections may depend on genus and the number of markings. -/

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


open Pieces Collision

def ForgetfulDegrees (g n : ℕ) : Prop :=
  ∃ (ι κ : Type) (Y : ι → Family g n) (Z : κ → Family g (n + 1))
    (_ : ∀ i, LocallyOfFiniteType (Y i).ground) (_ : ∀ j, LocallyOfFiniteType (Z j).ground)
    (P : Pieces Y (WP.dimension g n)) (Q : Pieces Z (WP.dimension g (n + 1)))
    (R : P.Pairs) (S : Q.Pairs) (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))
    (N M : ℕ) (U : P.FiniteCover N) (V : Q.FiniteCover M)
    (a : AtlasUnion.Connections R) (b : AtlasUnion.Connections S) (_ : Divisors F),
    StableMarkedFamilyOver.chartAtlas Y ∧ StableMarkedFamilyOver.chartAtlas Z ∧
    (∀ i, HasDegree F U V (exceptionConnection a b F i) 1) ∧
    HasDegree F U V (b 0) (2 * (g : ℝ) - 2 + n)

theorem forgetful_pairings (g : ℕ) (d : List ℤ) (h : WP.Stable g d.length)
    (f : ForgetfulDegrees g d.length) :
    geometricPsi g (0 :: d) = ∑ j ∈ Finset.range d.length, geometricPsi g (d.set j (d[j]! - 1)) ∧
    geometricPsi g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi g d := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, F, _, _, U, V, a, b, D, hY, hZ, hs, hd⟩ := f
  exact ⟨geometric_string d F U V a b D hY hZ h hs, geometric_dilaton d F U V a b D hY hZ h hd⟩


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
