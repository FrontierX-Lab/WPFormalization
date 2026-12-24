import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniversalMetric

/-! Moving-point coordinates on a fixed retained curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open IsManifold
namespace Sphere.Universal

variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "C₅" => StableMarkedCurveFamily K₀ 0 (qₙ + 4)
local notation "C₄" => StableMarkedCurveFamily K₀ 0 (qₙ + 3)
local notation "R₀" x:max => retainedCurve h₄ x
open Physical Pieces
open scoped Real

variable {T : StableMarkedCurveFamily K₀ 0 (qₙ + 3)} [Smooth T.prestable.projection]
    {C : StableMarkedCurveFamily K₀ 0 (qₙ + 4)} [Smooth C.prestable.projection]
    (U : UniformizesCurves (stable_count qₙ))
    (α : retainedCurve (stable_count qₙ) C ⟶ T) (A : AtMark C)
    (D : Disk T.prestable.projection) {x : ℂ}

theorem move_transfer (hx : x ∈ ball 0 D.r) (ho : ∀ i, D.point x ≠ T.prestable.marks i)
    (hα : C.prestable.marks 0 ≫ α.iso.hom = D.point x) :
    ∃ η : ℂ → ℂ, AnalyticAt ℂ η 0 ∧ η 0 = x ∧ deriv η 0 ≠ 0 ∧
      Real.exp (A.logArea h₄ U) = Real.exp (hyperbolicLog h₄ U D x) *
        Complex.normSq (deriv η 0) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), (parametrization h₅ (C := C) A.D w).point ≫ α.iso.hom =
        D.point (η w) := by
  let _ : Smooth (R₀ C).prestable.projection := ‹Smooth C.prestable.projection›
  let E := D.along (Groupoid.inv α)
  have he (s : ℂ) : E.point s = D.point s ≫ α.iso.inv :=
    Disk.along_point (Groupoid.inv α) D s
  have h₀ : (0 : ℂ) ∈ ball 0 A.D.r := mem_ball_self A.D.pos
  have hc : A.D.point 0 = E.point x := by
    rw [A.center, he, ← hα, Category.assoc, α.iso.hom_inv_id]
    exact (Category.comp_id _).symm
  have hz : (0 : ℂ) ∈ A.D.overlap E := ⟨h₀, x, hx, hc⟩
  have ht : A.D.transfer E 0 = x := A.D.transfer_eq E h₀ hx hc
  refine ⟨_, A.D.transfer_analytic E hz, ht, disk_deriv (C := C) A.D E hz, ?_, ?_⟩
  · have ha := hyperbolic_change h₄ U U (C := R₀ C) (C' := T) A.D D (Groupoid.inv α)
      hz (fun i => by
        change D.point (A.D.transfer E 0) ≠ _
        rw [ht]
        exact ho i)
    change Real.exp (A.logArea h₄ U) = Real.exp (hyperbolicLog h₄ U D (A.D.transfer E 0)) *
      _ at ha
    rw [ht] at ha
    exact ha
  filter_upwards [(A.D.overlap_open E).eventually_mem hz] with w hw
  rw [param_point h₅ A.D hw.1, (A.D.moves E hw).2, he, Category.assoc, α.iso.inv_hom_id]
  exact Category.comp_id _

end Sphere.Universal
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
