import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreReturn

/-! The old disk and marked disk measure the same area and test differential. -/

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


variable {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    (H : Fresh C) (U : UniformizesCurves hr)
    (D : Disk C.prestable.projection) (A : AtMark H.family)
    {z : ℂ} (hz : z ∈ ball 0 D.r) (hp : H.a = D.point z)
    (ho : ∀ i, H.a ≠ C.prestable.marks i)

local instance fresh_smooth : Smooth H.family.prestable.projection :=
  ‹Smooth C.prestable.projection›

def retainFresh : C ⟶ retainedCurve hr H.family :=
  { iso := Iso.refl _
    hom_over := Category.id_comp C.prestable.projection
    marks := fun i => Category.comp_id (C.prestable.marks i) }

local notation "u" => Disk.along (C := C) (C' := retainedCurve hr H.family) (retainFresh hr H) D

set_option maxHeartbeats 420000 in
-- The two markings share the scheme and the projection only after unfolding the retained family.
include hz hp ho in
theorem retained_area {W : C.prestable.curve.Opens} (t : Γ(C.prestable.curve, W))
    (hw : ⊤ ≤ H.a ⁻¹ᵁ W) :
    ∃ a : ℂ, a ≠ 0 ∧ deriv (A.D.readOn t) 0 = deriv (D.readOn t) z * a ∧
      Real.exp (A.logArea hr U) = Real.exp (hyperbolicLog hr U D z) * Complex.normSq a := by
  let B : Disk C.prestable.projection := A.D
  let E : Disk C.prestable.projection  := (u)
  change ∃ a : ℂ, a ≠ 0 ∧ deriv (B.readOn t) 0 = deriv (D.readOn t) z * a ∧
      Real.exp (A.logArea hr U) = Real.exp (hyperbolicLog hr U D z) * Complex.normSq a
  have he (w : ℂ) : E.point w = D.point w := by
    exact (Disk.along_point (retainFresh hr H) D w).trans (Category.comp_id (D.point w))
  have h₀ : (0 : ℂ) ∈ ball 0 B.r := mem_ball_self B.pos
  have hc : B.point 0 = E.point z := A.center.trans (hp.trans (he z).symm)
  have hx : (0 : ℂ) ∈ B.overlap E := ⟨h₀,z,hz,hc⟩
  have ht : (B.transfer E) 0 = z := B.transfer_eq E h₀ hz hc
  refine ⟨_, disk_deriv B E hx, ?_, ?_⟩
  · have hl : ⊤ ≤ B.point 0 ⁻¹ᵁ W := by rw [hc, he, ← hp]; exact hw
    have ht' : ⊤ ≤ D.point z ⁻¹ᵁ W := by rw [← hp]; exact hw
    have hd : DifferentiableAt ℂ (D.readOn t) ((B.transfer E) 0) := by
      rw [ht]
      exact (D.analytic_readOn t (ball_subset_closedBall hz) ht').differentiableAt
    have hf : B.readOn t =ᶠ[𝓝 0] D.readOn t ∘ (B.transfer E) := by
      filter_upwards [B.on_open (ball_subset_closedBall h₀) hl,
        (B.overlap_open E).eventually_mem hx] with w hw' hw''
      have hm := (B.moves E hw'').2.trans (he ((B.transfer E) w))
      unfold Function.comp
      rw [B.readOn_eq _ hw']
      suffices ∀ h : ⊤ ≤ B.point w ⁻¹ᵁ W,
          actualMarkedOpenEvaluation (B.point w) _ h t = D.readOn t ((B.transfer E) w) from this _
      rw [hm]
      exact fun h => (D.readOn_eq _ h).symm
    rw [hf.deriv_eq, deriv_comp 0 hd (B.transfer_analytic E hx).differentiableAt, ht]
  have ha := hyperbolic_change hr U U (C := retainedCurve hr H.family) (C' := C) A.D D
    (retainFresh hr H) hx (fun i => by
      change D.point (B.transfer E 0) ≠ _
      rw [ht, ← hp]; exact ho i)
  change Real.exp (A.logArea hr U) = Real.exp (hyperbolicLog hr U D (B.transfer E 0)) * _ at ha
  rw [ht] at ha
  exact ha

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
