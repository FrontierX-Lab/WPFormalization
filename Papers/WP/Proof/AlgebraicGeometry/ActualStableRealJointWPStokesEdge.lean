import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPStokesCompact

/-! Separate the local boundary integral from the partition derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral Plane
open Physical.Liouville.Puncture

local notation "Ω" => ℂ → ℂ →L[ℝ] ℝ

variable {w : ℂ → ℝ} {b : Ω}

local notation "A" n:max => annulus ((n : ℝ) + 1)

theorem exterior_congr {z : ℂ} {v : ℂ → ℝ} (h : w =ᶠ[𝓝 z] v) (a : Ω) :
    exterior w a z = exterior v a z := by
  simp only [exterior, dir, h.fderiv_eq]

theorem exterior_int (hw : Test w) (hb : ∀ z ∈ tsupport w,
    ContDiffAt ℝ ∞ b z ∨ ∃ c, w =ᶠ[𝓝 z] fun _ => c) : Integrable (exterior w b) := by
  have hc : Continuous (exterior w b) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply exterior_cont hw.smooth
    by_cases hz : z ∈ tsupport w
    · exact hb z hz
    exact Or.inr ⟨0, notMem_tsupport_iff_eventuallyEq.mp hz⟩
  exact hc.integrable_of_hasCompactSupport (exterior_compact hw.compact b)

theorem edge (hw : Test w) (h : w =ᶠ[𝓝 (0 : ℂ)] 1) (a : Ω) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, exterior (A n * w) a = fun z => exterior w a z +
      (ball (0 : ℂ) r).indicator (exterior (A n) a) z := by
  obtain ⟨t, ht, hm⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : ℂ) hr) h : ball (0 : ℂ) r ∩ {z | w z = 1} ∈ 𝓝 (0 : ℂ))
  let L := (tsupport w ∪ closedBall (0 : ℂ) r) \ ball (0 : ℂ) t
  have hc : IsCompact L :=
    (hw.compact.union (isCompact_closedBall _ _)).diff isOpen_ball
  have hz : (0 : ℂ) ∉ L := fun he => he.2 (mem_ball_self ht)
  filter_upwards [annulus_away hc hz] with n hn
  funext z
  by_cases ht' : z ∈ ball (0 : ℂ) t
  · have he : w =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds ht'] with y hy using (hm hy).2
    have h' : A n * w =ᶠ[𝓝 z] A n := by
      filter_upwards [he] with y hy
      simp [hy]
    rw [exterior_congr h', (exterior_constant he a).self_of_nhds, indicator_of_mem (hm ht').1]
    simp
  by_cases hl : z ∈ tsupport w ∪ closedBall (0 : ℂ) r
  · have he : A n =ᶠ[𝓝 z] fun _ => 1 := hn z ⟨hl, ht'⟩
    have h' : A n * w =ᶠ[𝓝 z] w := by
      filter_upwards [he] with y hy
      simp [hy]
    rw [exterior_congr h']
    by_cases hh : z ∈ ball (0 : ℂ) r
    · rw [indicator_of_mem hh, (exterior_constant he a).self_of_nhds]
      simp
    rw [indicator_of_notMem hh, add_zero]
  have ho : z ∉ tsupport w := fun h => hl (Or.inl h)
  have h' : A n * w =ᶠ[𝓝 z] w := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ho] with y hy
    simp [hy]
  rw [exterior_congr h', indicator_of_notMem (fun h => hl (Or.inr (ball_subset_closedBall h))),
    add_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.PuncturedStokes
