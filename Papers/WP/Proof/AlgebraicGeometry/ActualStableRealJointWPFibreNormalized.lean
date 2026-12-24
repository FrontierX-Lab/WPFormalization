import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreBranch

/-! The cotangent norm is read off any branch normalized by the actual upper frame. -/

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


open scoped UpperHalfPlane
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Liouville WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.BorderedWP

variable (U V : UniformizesCurves hr) (r : unit K₀ ≅ markedCotangent F 0)
local notation "Γ₀" => linearGroup (markedImage (Classical.choose (U (retainedCurve hr F))))
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ₀)
local notation "P₀" => develop hr U (retainedCurve hr F)

theorem any_weight (A : AtMark F) (x : Retained.Chart F 0) :
    cotangentWeight hr V r = A.weight hr x r U :=
  ((atMarkDisc hr F).weight_change hr A (Iso.refl F) (chart_exists F 0).some x
    r r V U).trans (A.weight_change hr A (Iso.refl F) x x r r U U).symm

theorem normalized_weight {b : ℂ → ℂ} {φ : ℝ} (h : NormalizedBranch hr U r b)
    (hp : PullMetric φ b 0) :
    cotangentWeight hr V r = 1 / (2 * Real.exp φ) := by
  obtain ⟨ha, _, A, x, t, ht, hd, hn, hv⟩ := h
  let f := P₀ ∘ parametrization hr (C := retainedCurve hr F) A.D
  have hb : ReadsArea (f ∘ t) 0 φ := by
    refine ⟨b, hp, ?_⟩
    filter_upwards [hv, ha.eventually_analyticAt] with w hw hu
    exact ⟨hu.differentiableAt, hw⟩
  have hm : t 0 ∈ ball 0 A.D.r := ht.symm ▸ mem_ball_self A.D.pos
  have ho := hyperbolic_ordinary hr U (C := retainedCurve hr F) A.D hm
    (fun i => by rw [ht, A.center]; exact free_position hr i)
  have h₁ := uniformized_disk hr (C := retainedCurve hr F) P₀ A.D hm
  have hn' : deriv t 0 ≠ 0 := left_ne_zero_of_mul (hn.trans_ne one_ne_zero)
  have he : Real.exp (areaLog (f ∘ t) 0) =
      Real.exp (areaLog f (t 0)) * Complex.normSq (deriv t 0) :=
    area_change (Diffeomorph.refl _ _ _) (fun p => ⟨p, rfl⟩) (fun p => ⟨p, rfl⟩)
      h₁ ho hd hn' EventuallyEq.rfl
  rw [hb.eq, ht] at he
  change Real.exp φ = Real.exp (A.logArea hr U) * _ at he
  have hu := congrArg Complex.normSq hn
  rw [Complex.normSq_mul, Complex.normSq_one] at hu
  rw [any_weight hr U V r A x, AtMark.weight, he]
  have hx := (Complex.normSq_pos.mpr hn').ne'
  field_simp
  nlinarith

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
