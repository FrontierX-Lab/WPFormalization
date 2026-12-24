import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyTermSum

/-! Localize the fields and the regular coordinates in a smaller product ball. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

namespace FamilyTerm

theorem extend {x : Total} {f : Total → ℝ} (h : ∀ᶠ t in 𝓝 x, ContDiffAt ℝ ∞ f t) :
    ∃ g : Total → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r, hr, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun z => b z * f z, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ closedBall x r
    · exact b.contDiff.contDiffAt.mul (he hz)
    apply (contDiffAt_const (c := 0)).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.eventually_mem hz] with y hy
    rw [b.zero_of_le_dist (le_of_not_ge (fun h' => hy (mem_closedBall.mpr h'))), zero_mul]
  filter_upwards [closedBall_mem_nhds x b.rIn_pos] with z hz
  rw [b.one_of_mem_closedBall hz, one_mul]

theorem pack {x : Model d} (H : Total → Place) (r : Place → Total)
    (a b u v : Total → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (C : Total → Prop)
    (h : ∀ᶠ p in 𝓝 (x, (0 : ℂ)), FamilyGerm (P := P) (j := j) H r p ∧ C p) :
    ∃ B : FamilyTerm P j, B.bump.chart = H ∧ B.first = a ∧ B.second = b ∧
      B.weight = u ∧ B.omega = v ∧ (∀ᶠ p in 𝓝 (x, (0 : ℂ)), B.bump.val p = 1) ∧
      ∀ᶠ y in 𝓝 x, B.Valid y ∧ ∀ z ∈ ball (0 : ℂ) B.radius, C (y, z) := by
  obtain ⟨c, hc, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let p : ContDiffBump (0 : ℂ) := ⟨c / 4, c / 2, by positivity, by linarith⟩
  let t : ContDiffBump (x, (0 : ℂ)) := ⟨c / 16, c / 8, by positivity, by linarith⟩
  have ht : tsupport (⇑t) ⊆ closedBall (x, (0 : ℂ)) (c / 8) :=
    closure_minimal (fun _ hz => mem_closedBall.mpr (le_of_not_ge
      (fun h' => hz (t.zero_of_le_dist h')))) isClosed_closedBall
  let U : FamilyBump P j := {
    chart := H, read := r, val := t, smooth := t.contDiff,
    compact := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      (Set.Subset.trans subset_closure ht)
    germ := fun _ hz => (he (closedBall_subset_closedBall (by linarith) (ht hz))).1 }
  have hi : ∀ q ∈ tsupport U.val, q.2 ∈ ball (0 : ℂ) p.rIn := by
    intro q hq
    rw [mem_ball]
    change dist q.2 0 < c / 4
    have hv' := mem_closedBall.mp (ht hq)
    rw [Prod.dist_eq, max_le_iff] at hv'
    exact hv'.2.trans_lt (by linarith)
  let B : FamilyTerm P j := ⟨U, p, c, half_lt_self hc, hi, u, a, b, v, hu, ha, hb, hv⟩
  refine ⟨B, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · filter_upwards [closedBall_mem_nhds _ t.rIn_pos] with q hq
    exact t.one_of_mem_closedBall hq
  filter_upwards [closedBall_mem_nhds x hc] with y hy
  have hy' (z : ℂ) (hz : z ∈ ball (0 : ℂ) c) : (y, z) ∈ closedBall (x, (0 : ℂ)) c := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨mem_closedBall.mp hy, (mem_ball.mp hz).le⟩
  exact ⟨fun z hz => (he (hy' z hz)).1, fun z hz => (he (hy' z hz)).2⟩

end FamilyTerm
end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
