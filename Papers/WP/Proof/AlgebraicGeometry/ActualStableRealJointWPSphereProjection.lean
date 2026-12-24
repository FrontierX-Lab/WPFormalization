import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereUniqueOverlap

/-! The two affine expressions of an analytic equivalence of marked spheres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.Cohomology Physical Pieces
namespace Sphere

variable {m n : ℕ} {h : 2 < 2 * 0 + m} {k : 2 < 2 * 0 + n}
    {C : StableMarkedCurveFamily G₀ 0 m} [Smooth C.prestable.projection]
    {B : StableMarkedCurveFamily G₀ 0 n} [Smooth B.prestable.projection]
    (e : Surface h C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Surface k B)

def expression (i j : Bool) (w : ℂ) := read k B j (e (loc h C i w))

theorem expression_at {i j : Bool} {x : ℂ} (hn : e (loc h C i x) ≠ loc k B (!j) 0) :
    loc k B j (expression e i j x) = e (loc h C i x) := by
  obtain ⟨z, hz⟩ := (loc_range k B j _).mpr hn
  rw [expression, hz, read_loc]

theorem expression_diff {i j : Bool} {x : ℂ} (hn : e (loc h C i x) ≠ loc k B (!j) 0) :
    DifferentiableAt ℂ (expression e i j) x := by
  have h₁ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e (loc h C i x) :=
    (e.contMDiff _).of_le (by simp)
  have h₂ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (read k B j) (e (loc h C i x)) := by
    rw [← expression_at e hn]
    exact read_analytic _ _ _ _
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (expression e i j) x :=
    ((h₂.comp _ h₁).comp x (loc_analytic h C i x))
  exact (contMDiffAt_iff_contDiffAt.mp hd).differentiableAt (by simp)

theorem away_near {i j : Bool} {x : ℂ} (hn : e (loc h C i x) ≠ loc k B (!j) 0) :
    ∀ᶠ z in 𝓝 x, e (loc h C i z) ≠ loc k B (!j) 0 := by
  have ht := (e.continuous.continuousAt.comp (loc_analytic h C i x).continuousAt)
  exact ht.eventually (eventually_ne_nhds hn)

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
