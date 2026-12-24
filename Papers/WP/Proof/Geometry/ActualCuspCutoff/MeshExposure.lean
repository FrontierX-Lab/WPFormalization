import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshCover
/-! Dual supporting planes persist in every nearby normal coordinate system. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

theorem plane_add (N : Net F V) (w : V → ℝ) (x : X) (v u : ℂ) (i : V) :
    N.plane w x (v + u) i = N.plane w x v i - 2 * ⟪u, N.chart x i⟫_ℝ := by
  unfold plane chart
  rw [inner_add_left]
  ring

theorem plane_shift {u : ℂ} (hu : ‖u‖ ≤ 80000000 * ε)
    (hz : F.d x z ≤ 6) (hi : F.d x (N.site i) ≤ 30) :
    |N.power w z i - (N.plane w x (F.log x z + u) i + F.d x z ^ 2)| ≤ 10 ^ 10 * ε := by
  rw [N.plane_add]
  have h := abs_le.mp (N.plane_bound w (by linarith : F.d x z ≤ 30) hi)
  have hh : |⟪u, N.chart x i⟫_ℝ| ≤ 80000000 * ε * 30 :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hu hi (norm_nonneg _) (by have := F.positive; positivity))
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hh, F.positive]

namespace Face

variable (T : N.Face w)

theorem chart_bound (hw : Good w) (hx : F.d x T.center ≤ 6) (hi : i ∈ T.set) :
    ‖N.chart x i‖ ≤ 8 :=
  (F.tri x T.center (N.site i)).trans (by linarith [T.radius hw hi])

theorem side (hw : Good w) (hx : F.d x T.center ≤ 6) (a b : Fin 3) :
    ‖N.chart x (T.vertex a) - N.chart x (T.vertex b)‖ ≤ 20 :=
  (norm_sub_le _ _).trans (by
    linarith [T.chart_bound hw hx (T.mem a), T.chart_bound hw hx (T.mem b)])

theorem det (hw : Good w) (hx : F.d x T.center ≤ 6) :
    1 / 1000 ≤ |Mesh.det (N.chart x (T.vertex 1) - N.chart x (T.vertex 0))
      (N.chart x (T.vertex 2) - N.chart x (T.vertex 0))| :=
  (T.cluster hw).det_lower hw hx

theorem plane_gap (hw : Good w) (hx : F.d x T.center ≤ 6) (j : Fin 3) :
    |N.plane w x (F.log x T.center) (T.vertex j) -
      N.plane w x (F.log x T.center) (T.vertex 0)| ≤ 4000 * ε := by
  have hb (r : Fin 3) :=
    abs_le.mp (N.plane_bound w (by linarith : F.d x T.center ≤ 30)
      (show F.d x (N.site (T.vertex r)) ≤ 30 from
        (T.chart_bound hw hx (T.mem r)).trans (by norm_num)))
  rw [abs_le]
  constructor <;> linarith [hb 0, hb j, abs_le.mp (T.pair (T.mem j) (T.mem 0)), F.positive]

theorem correct (hw : Good w) (hx : F.d x T.center ≤ 6) :
    ∃ u : ℂ, ‖u‖ ≤ 80000000 * ε ∧ ∀ i ∈ T.set,
      N.plane w x (F.log x T.center + u) i =
      N.plane w x (F.log x T.center + u) (T.vertex 0) := by
  obtain ⟨u, h₁, h₂, hu⟩ := power_correction (T.side hw hx 1 0) (T.side hw hx 2 0)
    (T.det hw hx) (T.plane_gap hw hx 1) (T.plane_gap hw hx 2)
  refine ⟨u, by linarith, fun i hi => ?_⟩
  rw [inner_sub_right] at h₁ h₂
  rw [N.plane_add, N.plane_add]
  rcases T.cases hi with rfl | rfl | rfl
  · rfl
  · linarith only [h₁]
  · linarith only [h₂]

theorem expose (hw : Good w) (hs : N.protectedSites w) (hx : F.d x T.center ≤ 6) :
    ∃ v : ℂ, ∃ c : ℝ, (∀ i, c ≤ N.plane w x v i) ∧
      ∀ i, N.plane w x v i = c ↔ i ∈ T.set := by
  obtain ⟨u, hu, he⟩ := T.correct hw hx
  let v := F.log x T.center + u
  let c := N.plane w x v (T.vertex 0)
  have hv : ‖v‖ ≤ 7 := by
    have h₀ : ‖F.log x T.center‖ ≤ 6 := hx
    exact (norm_add_le _ _).trans (by linarith [F.small])
  have h₀ := abs_le.mp (plane_shift (w := w) hu hx
    (show F.d x (N.site (T.vertex 0)) ≤ 30 from
      (T.chart_bound hw hx (T.mem 0)).trans (by norm_num)))
  have hlt (i : V) (hi : i ∉ T.set) : c < N.plane w x v i := by
    by_cases h : F.d x (N.site i) ≤ 30
    · have hi' := abs_le.mp (plane_shift (w := w) hu hx h)
      unfold c v
      linarith [T.gap hw hs hi, F.positive]
    · have h₁ : 23 < ‖F.log x (N.site i) - v‖ :=
        lt_of_lt_of_le (by
          change 23 < F.d x (N.site i) - ‖v‖
          linarith) (norm_sub_norm_le _ _)
      have h₂ : ‖F.log x (N.site (T.vertex 0)) - v‖ ≤ 15 :=
        (norm_sub_le _ _).trans
          ((add_le_add (T.chart_bound hw hx (T.mem 0)) hv).trans (by norm_num))
      unfold c
      suffices hh : N.plane w x v (T.vertex 0) + ‖v‖ ^ 2 <
          N.plane w x v i + ‖v‖ ^ 2 by linarith
      rw [N.plane_eq, N.plane_eq]
      nlinarith [(hw i).2, (hw (T.vertex 0)).1,
        norm_nonneg (F.log x (N.site (T.vertex 0)) - v)]
  refine ⟨v, c, fun i => ?_, fun i => ⟨fun h => ?_, he i⟩⟩
  · by_cases hi : i ∈ T.set
    · exact (he i hi).ge
    · exact (hlt i hi).le
  · by_contra hn
    exact (hlt i hn).ne' h

end Face

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
