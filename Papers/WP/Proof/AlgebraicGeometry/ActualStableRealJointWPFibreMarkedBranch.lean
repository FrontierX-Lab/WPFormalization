import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreNormalized

/-! A normalized developing branch in any marked uniformization reads the same weight. -/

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

open WP.V5.GenuineChildCut
variable (V : UniformizesCurves hr) (ρ : MarkedRepresentation (actualWPPeripheral g n hr) 0)
    (e : Surface hr (retainedCurve hr F) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage ρ))
    (r : unit K₀ ≅ markedCotangent F 0)
local notation "Γ₀" => linearGroup (markedImage ρ)
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection (Γ₀)


def MarkedBranch (b : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ b 0 ∧ deriv b 0 ≠ 0 ∧
    ∃ (A : AtMark F) (x : Retained.Chart F 0) (t : ℂ → ℂ),
      t 0 = 0 ∧ AnalyticAt ℂ t 0 ∧ deriv t 0 * A.frameValue x r = 1 ∧
      ∀ᶠ w in 𝓝 0, ∃ v : ℍ, ↑v = b w ∧
        e (parametrization hr (C := retainedCurve hr F) A.D (t w)) = oldPoint Γ₀ (π₀ v)

theorem marked_weight (hm : ∀ i, e (marked hr i) = markedCentre ρ i)
    {b : ℂ → ℂ} {φ : ℝ} (h : MarkedBranch hr (F := F) ρ e r b) (hp : PullMetric φ b 0) :
    cotangentWeight hr V r = 1 / (2 * Real.exp φ) := by
  obtain ⟨ha, _, A, x, t, ht, hd, hn, hv⟩ := h
  let f := e ∘ parametrization hr (C := retainedCurve hr F) A.D
  have hb : ReadsArea (f ∘ t) 0 φ := by
    refine ⟨b, hp, ?_⟩
    filter_upwards [hv, ha.eventually_analyticAt] with w hw hu
    exact ⟨hu.differentiableAt, hw⟩
  let C := retainedCurve hr F
  let G := develop hr V C
  let l := G.symm.trans e
  have hm' (i : Fin n) : l (markedCentre (V C).choose i) = markedCentre ρ i := by
    change e ((develop hr V C).symm _) = _
    rw [← develop_mark hr V, Diffeomorph.symm_apply_apply, hm]
  have hm'' (i : Fin n) : l.symm (markedCentre ρ i) = markedCentre (V C).choose i :=
    l.symm_apply_eq.mpr (hm' i).symm
  have hz : t 0 ∈ ball 0 A.D.r := ht.symm ▸ mem_ball_self A.D.pos
  have ho := hyperbolic_ordinary hr V (C := C) A.D hz
    (fun i => by rw [ht, A.center]; exact free_position hr i)
  have h₁ := uniformized_disk hr (C := C) G A.D hz
  have hn' : deriv t 0 ≠ 0 := left_ne_zero_of_mul (hn.trans_ne one_ne_zero)
  have he : Real.exp (areaLog (f ∘ t) 0) =
      Real.exp (hyperbolicLog hr V (C := C) A.D (t 0)) * Complex.normSq (deriv t 0) := by
    refine area_change l (old_points (V C).choose l hm') (old_points ρ l.symm hm'')
      h₁ ho hd hn' ?_
    filter_upwards with w
    let a := parametrization hr (C := C) A.D (t w)
    exact congrArg e (G.symm_apply_apply a).symm
  rw [hb.eq, ht] at he
  change Real.exp φ = Real.exp (A.logArea hr V) * _ at he
  have hu := congrArg Complex.normSq hn
  rw [Complex.normSq_mul, Complex.normSq_one] at hu
  rw [any_weight hr V V r A x, AtMark.weight, he]
  have hx := (Complex.normSq_pos.mpr hn').ne'
  field_simp
  nlinarith

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
