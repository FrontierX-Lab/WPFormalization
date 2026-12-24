import Papers.WP.Proof.Geometry.CuspOpeningWedgeMeasure

/-! The original interpolation is locally Euclidean Lipschitz up to both
ribs at every positive finite height below the truncation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory
open scoped Topology

namespace WP.V5.CuspOpening

private theorem locally_bounded_lipschitz_product {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {f g : ℝ × ℝ → ℝ} {C D : NNReal}
    (hf : LipschitzOnWith C f K) (hg : LipschitzOnWith D g K) :
    ∃ E : NNReal, LipschitzOnWith E (fun p => f p * g p) K := by
  obtain ⟨A,hA⟩ := hK.bddAbove_image hf.continuousOn.norm
  obtain ⟨B,hB⟩ := hK.bddAbove_image hg.continuousOn.norm
  let E : NNReal := ⟨max A 0 * D + max B 0 * C,by positivity⟩
  refine ⟨E,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hu v hv
  rw [dist_eq_norm,dist_eq_norm]
  have hAu : ‖f u‖ ≤ max A 0 := (hA ⟨u,hu,rfl⟩).trans (le_max_left _ _)
  have hBv : ‖g v‖ ≤ max B 0 := (hB ⟨v,hv,rfl⟩).trans (le_max_left _ _)
  calc
    _ = ‖f u * (g u - g v) + (f u - f v) * g v‖ := by congr 1; ring
    _ ≤ ‖f u * (g u - g v)‖ + ‖(f u - f v) * g v‖ := norm_add_le _ _
    _ ≤ max A 0 * ((D:ℝ) * ‖u-v‖) + ((C:ℝ) * ‖u-v‖) * max B 0 := by
      simp only [norm_mul]
      exact add_le_add (mul_le_mul hAu (hg.norm_sub_le hu hv) (norm_nonneg _) (le_max_right _ _))
        (mul_le_mul (hf.norm_sub_le hu hv) hBv (norm_nonneg _) (by positivity))
    _ = _ := by
      change _ = (max A 0 * (D:ℝ) + max B 0 * (C:ℝ)) * ‖u-v‖
      ring

/-- The same explicit interpolation is Lipschitz on each compact
coordinate box bounded away from the ideal height. No derivative of a
Lipschitz seam trace is needed at its exceptional points. -/
theorem openingWedge_interpolation_lipschitzOn_box {d a Y : ℝ} (hd : 0 < d)
    (ha : 0 < a) (hDY : d*Y ≤ 1/4) (B : ℝ)
    {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    ∃ E : NNReal, LipschitzOnWith E
      (fun p : ℝ × ℝ => wedgeInterpolation d (logOpeningTrace f) p.2 p.1)
      (Icc a Y ×ˢ Icc (-B) B) := by
  let K := Icc a Y ×ˢ Icc (-B) B
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  let l (p : ℝ × ℝ) := Real.log p.1
  let m (p : ℝ × ℝ) := Real.log (seamHeight d p.1)
  let θ (p : ℝ × ℝ) := -p.2 / wedgeWidth d p.1
  have hS (p : ℝ × ℝ) (hp : p ∈ K) : 0 < p.1 ∧ d*p.1 ≤ 1/4 :=
    ⟨ha.trans_le hp.1.1,(mul_le_mul_of_nonneg_left hp.1.2 hd.le).trans hDY⟩
  have first : ContDiffOn ℝ 1 l K := by
    intro p hp
    have hfst : ContDiffAt ℝ 1 Prod.fst p := by fun_prop
    exact (hfst.log (hS p hp).1.ne').contDiffWithinAt
  have width (p : ℝ × ℝ) (hp : p ∈ K) :
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => wedgeWidth d q.1) p := by
    have harg : (1 - 4*d^2*p.1^2) ≠ 0 := by
      have hr := (radicand_bounds hd (hS p hp).1.le (hS p hp).2).1
      linarith
    have hpoly : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => 1 - 4*d^2*q.1^2) p := by fun_prop
    change ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (1 - Real.sqrt (1 - 4*d^2*q.1^2))/(2*d)) p
    exact (contDiffAt_const.sub (hpoly.sqrt harg)).div_const _
  have second : ContDiffOn ℝ 1 m K := by
    intro p hp
    have hden : 1 - d * wedgeWidth d p.1 ≠ 0 := by
      have h := (seam_denominator_bounds hd (hS p hp).1.le (hS p hp).2).1
      linarith
    have hfst : ContDiffAt ℝ 1 Prod.fst p := by fun_prop
    have hDiv : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => seamHeight d q.1) p :=
      hfst.div (contDiffAt_const.sub (contDiffAt_const.mul (width p hp))) hden
    have hheight := (hS p hp).1.trans_le
      (seamHeight_bounds hd (hS p hp).1.le (hS p hp).2).1
    exact (hDiv.log hheight.ne').contDiffWithinAt
  have angle : ContDiffOn ℝ 1 θ K := by
    intro p hp
    have hWidth : 0 < wedgeWidth d p.1 :=
      (mul_pos hd (sq_pos_of_pos (hS p hp).1)).trans_le
        (wedgeWidth_bounds hd (hS p hp).1.le (hS p hp).2).1
    have hn : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => -q.2) p := by fun_prop
    exact (hn.div (width p hp) hWidth.ne').contDiffWithinAt
  obtain ⟨A,hA⟩ := first.exists_lipschitzOnWith one_ne_zero hc hK
  obtain ⟨B',hB'⟩ := second.exists_lipschitzOnWith one_ne_zero hc hK
  obtain ⟨C,hC⟩ := angle.exists_lipschitzOnWith one_ne_zero hc hK
  have fA := hM.comp_lipschitzOnWith hA
  have fB := hM.comp_lipschitzOnWith hB'
  obtain ⟨D,hD⟩ := locally_bounded_lipschitz_product hK hC (fB.sub fA)
  exact ⟨M*A+D,fA.add hD⟩

/-- Interior of the original local region, in the same height/horizontal
coordinate order as the integrated wedge. -/
def openingWedgeInterior (d Y : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 Y ∧ p.2 ∈ Ioo (-wedgeWidth d p.1) 0}

theorem isOpen_openingWedgeInterior (d Y : ℝ) : IsOpen (openingWedgeInterior d Y) := by
  have hw : Continuous (wedgeWidth d) := by unfold wedgeWidth; fun_prop
  exact (continuous_fst.isOpen_preimage _ isOpen_Ioo).inter
    ((isOpen_lt (hw.comp continuous_fst).neg continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

/-- Every compact family of tests in the wedge is contained in the
interior of one Lipschitz coordinate box. The bound remains allowed to
depend on the test's distance to the ideal corner. -/
theorem openingWedge_lipschitzOn_neighborhood_of_compact {d Y : ℝ} (hd : 0 < d)
    (hDY : d*Y ≤ 1/4) {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f)
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) (hsub : S ⊆ openingWedgeInterior d Y) :
    ∃ (U : Set (ℝ × ℝ)) (E : NNReal), IsOpen U ∧ S ⊆ U ∧
      LipschitzOnWith E (fun p => wedgeInterpolation d (logOpeningTrace f) p.2 p.1) U := by
  by_cases hne : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hne continuous_fst.continuousOn
    have hp₀ := (hsub hp).1.1
    let a := p.1 / 2
    let B := 2*d*Y^2 + 1
    let U := Ioo a Y ×ˢ Ioo (-B) B
    obtain ⟨E,hE⟩ := openingWedge_interpolation_lipschitzOn_box hd (half_pos hp₀) hDY B hM
    refine ⟨U,E,isOpen_Ioo.prod isOpen_Ioo,?_,
      hE.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)⟩
    intro q hq
    have hq' := hsub hq
    have hminq := hmin hq
    have hqD := (mul_le_mul_of_nonneg_left hq'.1.2.le hd.le).trans hDY
    have hw := (wedgeWidth_bounds hd hq'.1.1.le hqD).2
    have hw' := hw.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hq'.1.1.le (hq'.1.1.trans hq'.1.2).le).mpr hq'.1.2.le) (by positivity : 0 ≤ 2*d))
    have hB : 0 < B := by dsimp [B]; positivity
    exact ⟨⟨(half_lt_self hp₀).trans_le hminq,hq'.1.2⟩,
      ⟨by dsimp [B]; linarith only [hw',hq'.2.1],hq'.2.2.trans hB⟩⟩
  · exact ⟨∅,0,isOpen_empty,(Set.not_nonempty_iff_eq_empty.mp hne).le,
      LipschitzOnWith.of_dist_le_mul (by simp)⟩

end WP.V5.CuspOpening
