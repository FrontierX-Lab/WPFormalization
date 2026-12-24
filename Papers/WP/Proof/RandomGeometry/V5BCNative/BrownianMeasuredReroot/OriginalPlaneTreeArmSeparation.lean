import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStarReduction

/-! Compactness gives a uniform positive gap on each visited geodesic
segment. The arm need not admit a continuous lift to contour time. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

def tolerance (l : ℕ) : ℝ := 1 / ((l : ℝ) + 1)

theorem tolerance_pos (l : ℕ) : 0 < tolerance l := by unfold tolerance; positivity

def Separated {V : Type} (D : V → V → ℝ) (n i : ℕ) (a R ε : ℝ)
    (y : ℕ → V) (z : ℝ → V) : Prop :=
  ∀ k : ℕ, i < k → k < n → ∀ r : ℝ, 0 ≤ r → r ≤ a →
    let b := ((k - i : ℕ) : ℝ) * a + r
    b ≤ R → ε < max (D (y (k + 1)) (z b) - r) (D (y (k + 2)) (z b) - (a - r))

variable {q : Observation} {n i : ℕ} {a : ℝ} {y : ℕ → I} {z : ℝ → I}

private theorem arm_continuous (hq : MetricBounds q.1) {R : ℝ}
    (hz : ∀ r t, 0 ≤ r → r ≤ t → t ≤ R → q.1.2 (z r, z t) = t - r)
    (u : I) (d : ℝ) (hd : 0 ≤ d) :
    ContinuousOn (fun r => q.1.2 (u, z (d + r))) (Icc 0 a ∩ Iic (R - d)) := by
  suffices h : LipschitzOnWith 1 (fun r => q.1.2 (u, z (d + r))) (Icc 0 a ∩ Iic (R - d)) from
    h.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hu : 0 ≤ d + x := add_nonneg hd hx.1.1
  have hv : 0 ≤ d + y := add_nonneg hd hy.1.1
  have hw : d + x ≤ R := (add_comm d x).trans_le (le_sub_iff_add_le.mp hx.2)
  have hw' : d + y ≤ R := (add_comm d y).trans_le (le_sub_iff_add_le.mp hy.2)
  have he : q.1.2 (z (d + x), z (d + y)) = |x - y| := by
    rcases le_total x y with he | he
    · rw [hz _ _ hu (by linarith) hw', abs_of_nonpos (sub_nonpos.mpr he)]
      ring
    · rw [hq.2.2.1, hz _ _ hv (by linarith) hw, abs_of_nonneg (sub_nonneg.mpr he)]
      ring
  have h₁ := hq.2.2.2.1 u (z (d + x)) (z (d + y))
  have h₂ := hq.2.2.2.1 u (z (d + y)) (z (d + x))
  rw [hq.2.2.1 (z (d + y)), he] at h₂
  rw [he] at h₁
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  constructor <;> linarith only [h₁, h₂]

theorem eventual_separation (hq : MetricBounds q.1) (ha : 0 < a)
    (hz : ∀ r t, 0 ≤ r → r ≤ t → t ≤ q.1.2 (z 0, q.2) → q.1.2 (z r, z t) = t - r)
    (h : Avoids q n i a y z) :
    ∀ᶠ l : ℕ in atTop, Separated (fun s t => q.1.2 (s, t)) n i a (q.1.2 (z 0, q.2))
      (2 * tolerance l) y z := by
  let R := q.1.2 (z 0, q.2)
  let B (k : ℕ) := ((k - i : ℕ) : ℝ) * a
  let T (k : ℕ) := Icc 0 a ∩ Iic (R - B k)
  let F (k : ℕ) (r : ℝ) := max (q.1.2 (y (k + 1), z (B k + r)) - r)
    (q.1.2 (y (k + 2), z (B k + r)) - (a - r))
  have he (k : ℕ) (hik : i < k) (hkn : k < n) :
      ∀ᶠ l : ℕ in atTop, ∀ r ∈ T k, 2 * tolerance l < F k r := by
    by_cases hne : (T k).Nonempty
    · have hb : 0 ≤ B k := by unfold B; positivity
      have hc : ContinuousOn (F k) (T k) :=
        ((arm_continuous (a := a) hq hz (y (k + 1)) (B k) hb).sub continuousOn_id).sup
          ((arm_continuous hq hz (y (k + 2)) (B k) hb).sub
            ((continuousOn_const (c := a)).sub continuousOn_id))
      have ht : IsCompact (T k) := isCompact_Icc.inter_right isClosed_Iic
      obtain ⟨r, hr, hm⟩ := ht.exists_isMinOn hne hc
      have hpos : 0 < F k r := by
        by_contra! hbad
        obtain ⟨h₁, h₂⟩ := max_le_iff.mp hbad
        apply h k hik hkn r hr.1.1 hr.1.2
          ((add_comm (B k) r).trans_le (le_sub_iff_add_le.mp hr.2))
        rw [hq.2.2.1 (z _)]
        exact ⟨sub_nonpos.mp h₁, sub_nonpos.mp h₂⟩
      have hs : Tendsto (fun l => 2 * tolerance l) atTop (𝓝 (0 : ℝ)) := by
        simpa only [mul_zero, tolerance] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      filter_upwards [hs.eventually (gt_mem_nhds hpos)] with l hl t ht'
      exact hl.trans_le (hm ht')
    · exact Eventually.of_forall fun _ t ht => (hne ⟨t, ht⟩).elim
  have hall := (eventually_all_finset (Finset.Ioo i n)).mpr
    (fun k hk => he k (Finset.mem_Ioo.mp hk).1 (Finset.mem_Ioo.mp hk).2)
  filter_upwards [hall] with l hl k hik hkn r hr hr' b hb
  exact hl k (Finset.mem_Ioo.mpr ⟨hik, hkn⟩) r
    ⟨⟨hr, hr'⟩, le_sub_iff_add_le.mpr ((add_comm _ _).trans_le hb)⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
