import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLabelInterpolation

/-! The supremum interpolation error for the actual BC step labels
is a Borel scalar. Rational samples retain every label value near
a turn with the original adjacent-edge convention. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter MeasureTheory
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC

open Common WPQStarClassCoupling

private abbrev RationalContourTime := {q : ℚ // (q:ℝ) ∈ Icc (0:ℝ) 1}

private def rationalContourTime (q : RationalContourTime) : I := ⟨(q.val:ℝ),q.property⟩

private theorem actual_opposite_label_near_rational
    (t : StrictFiniteTree 0) (u : I) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : RationalContourTime, dist (rationalContourTime q) u < ε ∧
      actualOppositeContourLabelValue t (rationalContourTime q) = actualOppositeContourLabelValue t u ∧
      let x := ((finiteContourOppositeVisits t.val).length:ℝ)*(rationalContourTime q:ℝ)
      ((⌈x⌉₊:ℕ):ℝ) ≠ x := by
  let D : ℝ := (finiteContourOppositeVisits t.val).length
  have hD : 0 < D := Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
  by_cases hu : (u:ℝ) = 0
  · obtain ⟨r,hr,hR⟩ := exists_rat_btwn
      (lt_min hε (lt_min zero_lt_one (one_div_pos.mpr hD)))
    have hrε : (r:ℝ) < ε := hR.trans_le (min_le_left _ _)
    have hr₁ : (r:ℝ) < 1 := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hrD : (r:ℝ) < 1/D := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hLow : 0 < D*(r:ℝ) := mul_pos hD hr
    have hUp : D*(r:ℝ) < 1 := mul_comm (r:ℝ) D ▸ (lt_div_iff₀ hD).mp hrD
    have hC : ⌈D*(r:ℝ)⌉₊ = 1 := (Nat.ceil_eq_iff (one_ne_zero : (1:ℕ) ≠ 0)).mpr
      ⟨by simpa only [Nat.sub_self,Nat.cast_zero] using hLow,by simpa only [Nat.cast_one] using hUp.le⟩
    let q : RationalContourTime := ⟨r,⟨hr.le,hr₁.le⟩⟩
    refine ⟨q,?_,?_,?_⟩
    · change dist (r:ℝ) (u:ℝ) < ε
      rw [hu,Real.dist_eq,sub_zero,abs_of_pos hr]
      exact hrε
    · change actualOppositeContourEdgeLabel t (⌈D*(r:ℝ)⌉₊-1) =
        actualOppositeContourEdgeLabel t (⌈D*(u:ℝ)⌉₊-1)
      rw [hu,hC,mul_zero,Nat.ceil_zero]
    · change ((⌈D*(r:ℝ)⌉₊:ℕ):ℝ) ≠ D*(r:ℝ)
      rw [hC,Nat.cast_one]
      exact hUp.ne'
  have hU : 0 < (u:ℝ) := lt_of_le_of_ne u.property.1 (fun h => hu h.symm)
  let c := ⌈D*(u:ℝ)⌉₊
  have hc : c ≠ 0 := (Nat.ceil_pos.mpr (mul_pos hD hU)).ne'
  have hCell := (Nat.ceil_eq_iff hc).mp (show ⌈D*(u:ℝ)⌉₊ = c from rfl)
  have hA : ((c-1:ℕ):ℝ)/D < (u:ℝ) := (div_lt_iff₀ hD).mpr (mul_comm D (u:ℝ) ▸ hCell.1)
  have hNear : max (((c-1:ℕ):ℝ)/D) ((u:ℝ)-ε) < (u:ℝ) :=
    max_lt_iff.mpr ⟨hA,sub_lt_self _ hε⟩
  obtain ⟨r,hr₀,hr₁⟩ := exists_rat_btwn hNear
  have hR₀ : ((c-1:ℕ):ℝ)/D < (r:ℝ) := (le_max_left _ _).trans_lt hr₀
  have hR₁ : (u:ℝ)-ε < (r:ℝ) := (le_max_right _ _).trans_lt hr₀
  let q : RationalContourTime := ⟨r,⟨(by positivity : 0 ≤ ((c-1:ℕ):ℝ)/D).trans hR₀.le,
    hr₁.le.trans u.property.2⟩⟩
  have hUp : D*(r:ℝ) < (c:ℝ) := (mul_lt_mul_of_pos_left hr₁ hD).trans_le hCell.2
  have hC : ⌈D*(r:ℝ)⌉₊ = c := by
    apply (Nat.ceil_eq_iff hc).mpr
    exact ⟨mul_comm (r:ℝ) D ▸ (div_lt_iff₀ hD).mp hR₀,hUp.le⟩
  refine ⟨q,?_,?_,?_⟩
  · change dist (r:ℝ) (u:ℝ) < ε
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hr₁)]
    linarith only [hR₁]
  · change actualOppositeContourEdgeLabel t (⌈D*(r:ℝ)⌉₊-1) =
      actualOppositeContourEdgeLabel t (c-1)
    rw [hC]
  · change ((⌈D*(r:ℝ)⌉₊:ℕ):ℝ) ≠ D*(r:ℝ)
    rw [hC]
    exact hUp.ne'

/-- The ordinary turn convention reads an open visit arbitrarily near
every time. The label is unchanged and the new time is no turn. -/
theorem actual_ordinary_label_near_open_visit
    (t : StrictFiniteTree 0) (s : I) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : I, dist v s < ε ∧
      actualOrdinaryContourLabelValue t v = actualOrdinaryContourLabelValue t s ∧
      let x := ((finiteContourOppositeVisits t.val).length:ℝ)*(unitInterval.symm v:ℝ)
      ((⌈x⌉₊:ℕ):ℝ) ≠ x := by
  obtain ⟨q,hq,hL,hOpen⟩ := actual_opposite_label_near_rational t (unitInterval.symm s) ε hε
  let v := unitInterval.symm (rationalContourTime q)
  have ht : unitInterval.symm v = rationalContourTime q := unitInterval.symm_symm _
  refine ⟨v,?_,?_,?_⟩
  · rw [←unitInterval.symm_symm s]
    change |(1-(rationalContourTime q:ℝ))-(1-(unitInterval.symm s:ℝ))| < ε
    rw [show (1-(rationalContourTime q:ℝ))-(1-(unitInterval.symm s:ℝ)) =
      (unitInterval.symm s:ℝ)-(rationalContourTime q:ℝ) by ring,abs_sub_comm]
    exact hq
  · unfold actualOrdinaryContourLabelValue
    rwa [ht]
  · dsimp only
    rwa [ht]

/-- The exact uniform interpolation error in a Borel real coordinate.
It is read via the countable rational grid in the opposite clock, which
has the same absolute sup error over the original ordinary clock. -/
def actualOrdinaryLabelInterpolationError (n : ℕ) (t : StrictFiniteTree 0) : ℝ≥0∞ :=
  ⨆ q : RationalContourTime, ENNReal.ofReal
    |continuousActualOrdinaryLabelPath n t (unitInterval.symm (rationalContourTime q)) -
      ((n:ℝ)+1)^(-(1/4:ℝ))*actualOppositeContourLabelValue t (rationalContourTime q)|

theorem measurable_actualOrdinaryLabelInterpolationError (n : ℕ) :
    Measurable (actualOrdinaryLabelInterpolationError n) := by
  let : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
  let : BorelSpace C(I,ℝ) := ⟨rfl⟩
  unfold actualOrdinaryLabelInterpolationError
  apply Measurable.iSup
  intro q
  let t₀ := rationalContourTime q
  let f (g : C(I,ℝ)) := g (unitInterval.symm t₀)
  let h (t : StrictFiniteTree 0) := (t,t₀)
  let read (p : StrictFiniteTree 0×I) := actualOppositeContourLabelValue p.1 p.2
  have hF : Measurable f := (continuous_eval_const _).measurable
  have hh : Measurable h := measurable_id.prodMk measurable_const
  have hR : Measurable read := measurable_actualOppositeContourLabelValue
  change Measurable (fun t => ENNReal.ofReal |(f ∘ continuousActualOrdinaryLabelPath n) t -
    ((n:ℝ)+1)^(-(1/4:ℝ))*(read ∘ h) t|)
  exact ENNReal.measurable_ofReal.comp (((hF.comp (measurable_continuousActualOrdinaryLabelPath n)).sub
    ((hR.comp hh).const_mul _)).abs)

/-- The measurable error is exactly the all-time interpolation bound,
including the turn endpoints of the literal finite labels. -/
theorem actual_ordinary_label_interpolation_error_le_iff
    (n : ℕ) (t : StrictFiniteTree 0) (ε : ℝ) (hε : 0 ≤ ε) :
    actualOrdinaryLabelInterpolationError n t ≤ ENNReal.ofReal ε ↔
      ∀ s : I, |continuousActualOrdinaryLabelPath n t s -
        ((n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue t s| ≤ ε := by
  let a := ((n:ℝ)+1)^(-(1/4:ℝ))
  let F (u : I) := continuousActualOrdinaryLabelPath n t (unitInterval.symm u)
  let L (u : I) := actualOppositeContourLabelValue t u
  constructor
  · intro h s
    let u := unitInterval.symm s
    have hRat (q : RationalContourTime) : |F (rationalContourTime q)-a*L (rationalContourTime q)| ≤ ε :=
      (ENNReal.ofReal_le_ofReal_iff hε).mp ((le_iSup _ q).trans h)
    have hU : |F u-a*L u| ≤ ε := by
      by_contra! hBad
      have hF : Continuous F := (continuousActualOrdinaryLabelPath n t).continuous.comp unitInterval.continuous_symm
      have hOpen : IsOpen {u' : I | ε < |F u'-a*L u|} :=
        isOpen_lt continuous_const (hF.sub continuous_const).abs
      obtain ⟨r,hr,hCover⟩ := Metric.isOpen_iff.mp hOpen u hBad
      obtain ⟨q,hq,hQ,_⟩ := actual_opposite_label_near_rational t u r hr
      have hB := hCover (Metric.mem_ball.mpr hq)
      change ε < |F (rationalContourTime q)-a*L u| at hB
      change L (rationalContourTime q) = L u at hQ
      rw [←hQ] at hB
      exact hB.not_ge (hRat q)
    change |continuousActualOrdinaryLabelPath n t (unitInterval.symm (unitInterval.symm s))-
      a*actualOppositeContourLabelValue t (unitInterval.symm s)| ≤ ε at hU
    rwa [unitInterval.symm_symm] at hU
  · intro h
    apply iSup_le
    intro q
    apply ENNReal.ofReal_le_ofReal
    have hR := h (unitInterval.symm (rationalContourTime q))
    change |F (rationalContourTime q) -
      a*actualOppositeContourLabelValue t (unitInterval.symm (unitInterval.symm (rationalContourTime q)))| ≤ ε at hR
    rwa [unitInterval.symm_symm] at hR

/-- The exact additional measurable coordinate tends to zero on every
uniform ordinary BC label coupling, by the deterministic interpolation. -/
theorem actual_ordinary_label_interpolation_error_tendsto
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (Z : C(ℝ,ℝ))
    (H : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε) :
    Tendsto (fun n => actualOrdinaryLabelInterpolationError (tree n).val.1.numLeaves (tree n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases hTop : ε = ∞
  · simp [hTop]
  · have hPos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hTop
    filter_upwards [actual_ordinary_label_interpolation_uniform_error tree hSize Z H (ε.toReal/2) (half_pos hPos)]
      with n hn
    refine ((actual_ordinary_label_interpolation_error_le_iff _ _ (ε.toReal/2) (by positivity)).mpr
      (fun s => (hn s).le)).trans ?_
    exact (ENNReal.ofReal_le_ofReal (half_le_self hPos.le)).trans_eq (ENNReal.ofReal_toReal hTop)

end WP.V5.Brownian.BC
