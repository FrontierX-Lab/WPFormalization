import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreReading
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreRetainedArea

/-! The genuine hyperbolic norm on an unchanged lift from a fixed algebraic differential. -/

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


open Vertical Deligne.Adjunction
variable {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    (B : Lift hr C) [IsIso B.contract] (hB : ∀ j, B.point ≠ C.prestable.marks j)

local notation "H" => Fresh.ofPoint C (Lift.point B) (Lift.section_eq B) hB
local notation "Z" => Fresh.family (H)


variable (s : unit B.A.base ≅ markedCotangent B.A.family 0)
    (q : C.prestable.curve)
local notation "M" => Deligne.Adjunction.atlas C
local notation "W" => ActualRelativeCanonicalModuleFrame.originalOpen (M q)
local notation "r" => fibreFrame (Lift.x B) s
local notation "e" => MarkedFamilyIso.symm (backArrow hr B hB)
local notation "b" => returnedFrame (e) (r)


variable (U : UniformizesCurves hr) (D : Disk C.prestable.projection)

private theorem recovered {d a y f : ℂ} {A L : ℝ}
    (hd : d ≠ 0) (ha : a ≠ 0) (h : d * a = y * f)
    (he : A = L * Complex.normSq a) :
    y ≠ 0 ∧ Complex.normSq f / (2 * A) =
      Complex.normSq (d / y) / (2 * L) := by
  have hy := left_ne_zero_of_mul (h.symm.trans_ne (mul_ne_zero hd ha))
  rw [show d / y = f / a from (div_eq_div_iff hy ha).mpr (h.trans (mul_comm _ _)),
    map_div₀, he, div_div]
  exact ⟨hy, by congr 1; ring⟩

set_option maxHeartbeats 650000 in
-- Commit the unchanged curve isomorphism and the affine test to one set of coefficients.
include hB in
theorem fresh_formula {z : ℂ} (hz : z ∈ ball 0 D.r) (hp : B.point = D.point z)
    (h : ⊤ ≤ B.point ⁻¹ᵁ W) (t : Γ(C.prestable.curve, W)) (ht : deriv (D.readOn t) z ≠ 0) :
    letI : Smooth B.source.prestable.projection := by rw [← B.over_base]; infer_instance
    let c := D.readOn (jetFunction (C := C) q t) z * number B s q h
    c ≠ 0 ∧ cotangentWeight hr U (F := B.source) (r) =
      Complex.normSq (deriv (D.readOn t) z / c) / (2 * Real.exp (hyperbolicLog hr U D z)) := by
  let _ : Smooth B.source.prestable.projection := by rw [← B.over_base]; infer_instance
  let _ : Smooth (Z).prestable.projection := ‹Smooth C.prestable.projection›
  let A := atMarkDisc hr (Z)
  obtain ⟨x, hx⟩ := Retained.Chart.inside (Z) 0 (W) (top_unique h)
  have hj := read_at_fresh hr B hB s q A x h hx t
  have hv : D.readOn (jetFunction (C := C) q t) z =
      actualMarkedOpenEvaluation B.point (W) h (jetFunction (C := C) q t) := by
    suffices ∀ h : ⊤ ≤ B.point ⁻¹ᵁ W,
        D.readOn (jetFunction (C := C) q t) z =
        actualMarkedOpenEvaluation B.point (W) h (jetFunction (C := C) q t) from this h
    rw [hp]
    exact fun i => D.readOn_eq _ i
  obtain ⟨a, ha, he, hd⟩ := retained_area hr (H) U D A hz hp hB t h
  rw [← hv] at hj
  have hw := returned_weight hr U (e) (G := B.source) (r) A x
  dsimp only
  rw [hw, AtMark.weight]
  exact recovered ht ha (he.symm.trans hj) hd

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
