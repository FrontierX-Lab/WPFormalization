import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Connected
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Finset
open scoped NNReal ENNReal Topology
namespace WP.V5.Spectral.NetLowCount
variable {M : Type*} [MetricSpace M]

theorem small_balls_disjoint (r : ℝ≥0) :
    Pairwise (fun a b : netSet (M:=M) r =>
      Disjoint (ball a.val ((r:ℝ)/4)) (ball b.val ((r:ℝ)/4))) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  have hsep := netSet_separated (M:=M) r a.property b.property
    (fun he => hab (Subtype.ext he))
  have hsepR : (r:ℝ)/2 < dist a.val b.val := by
    change ((r/2 : ℝ≥0):ℝ≥0∞) < edist a.val b.val at hsep
    rw [edist_nndist] at hsep
    exact_mod_cast hsep
  have ha := mem_ball.mp hxa
  have hb := mem_ball.mp hxb
  have ht := dist_triangle a.val x b.val
  rw [dist_comm a.val x] at ht
  linarith

variable [MeasurableSpace M] [BorelSpace M]

theorem packing_measure_bound (r : ℝ≥0) (mu : Measure M) (I : Finset (netSet (M:=M) r))
    (A : Set M) (hA : ∀ i∈I, ball i.val ((r:ℝ)/4) ⊆ A) (v : ℝ≥0∞)
    (hv : ∀ i∈I, v ≤ mu (ball i.val ((r:ℝ)/4))) :
    (I.card : ℝ≥0∞)*v ≤ mu A := by
  calc
    _ = ∑ _i∈I, v := by simp
    _ ≤ ∑ i∈I, mu (ball i.val ((r:ℝ)/4)) := Finset.sum_le_sum hv
    _ = mu (⋃ i∈I, ball i.val ((r:ℝ)/4)) :=
      (measure_biUnion_finset (s:=I) (f:=fun i => ball i.val ((r:ℝ)/4))
        (by intro a _ b _ hab;exact small_balls_disjoint r hab)
        (fun _ _ => isOpen_ball.measurableSet)).symm
    _ ≤ _ := measure_mono (iUnion₂_subset hA)

/-- Actual vertices are bounded by original total area once ordinary
local ball noncollapse is supplied; no count estimate is an input. -/
theorem vertex_card_mul_volume_le [CompactSpace M] (r : ℝ≥0) (hr : 0<r)
    (mu : Measure M) (v : ℝ≥0∞)
    (hv : ∀ x : M, v ≤ mu (ball x ((r:ℝ)/4))) :
    (Nat.card (netSet (M:=M) r) : ℝ≥0∞)*v ≤ mu univ := by
  let : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
  simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using
    packing_measure_bound r mu Finset.univ Set.univ (fun _ _ => subset_univ _) v (fun i _ => hv i.val)

/-- The same disjoint actual balls give the local packing/overlap control.
It applies to the very same finite vertices, not a second covering. -/
theorem local_vertex_packing [CompactSpace M] (r : ℝ≥0) (hr : 0<r)
    (mu : Measure M) (v : ℝ≥0∞)
    (hv : ∀ x : M, v ≤ mu (ball x ((r:ℝ)/4))) (p : M) (R : ℝ) :
    letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
    (((Finset.univ.filter (fun c : netSet (M:=M) r => dist p c.val ≤ R)).card : ℕ) : ℝ≥0∞)*v ≤
      mu (ball p (R+(r:ℝ)/4)) := by
  let : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
  refine packing_measure_bound r mu
    (Finset.univ.filter (fun c : netSet (M:=M) r => dist p c.val ≤ R))
    (ball p (R+(r:ℝ)/4)) ?_ v ?_
  · intro c hc x hx
    have hcR := (Finset.mem_filter.mp hc).2
    have hxR := mem_ball.mp hx
    have ht := dist_triangle x c.val p
    rw [dist_comm c.val p] at ht
    apply mem_ball.mpr
    linarith
  · intro c _
    exact hv c.val

/-- Uniform local area bounds control the multiplicity of THESE averaging
balls. All sets are computed in the same original metric and measure. -/
theorem averaging_overlap_bound [CompactSpace M] (r : ℝ≥0) (hr : 0<r)
    (mu : Measure M) (a b : ℝ) (ha : 0<a) (hb : 0≤b)
    (hlo : ∀ x : M, ENNReal.ofReal a ≤ mu (ball x ((r:ℝ)/4)))
    (hhi : ∀ x : M, mu (ball x (5*(r:ℝ)/4)) ≤ ENNReal.ofReal b) (x : M) :
    letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
    (((Finset.univ.filter (fun c : netSet (M:=M) r => dist x c.val < (r:ℝ))).card : ℕ) : ℝ) ≤ b/a := by
  classical
  let : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
  let I : Finset (netSet (M:=M) r) := Finset.univ.filter (fun c : netSet (M:=M) r => dist x c.val < (r:ℝ))
  have hh : (I.card : ℝ≥0∞)*ENNReal.ofReal a ≤ mu (ball x (5*(r:ℝ)/4)) := by
    refine packing_measure_bound r mu I (ball x (5*(r:ℝ)/4)) ?_ _ ?_
    · intro c hc y hy
      have hcR := (Finset.mem_filter.mp hc).2
      have hyR := mem_ball.mp hy
      have ht := dist_triangle y c.val x
      rw [dist_comm c.val x] at ht
      exact mem_ball.mpr (by linarith)
    · intro c _
      exact hlo c.val
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh.trans (hhi x))
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal hb] at hreal
  exact (le_div_iff₀ ha).mpr hreal

/-- Arbitrary-radius multiplicity in the SAME net, from true small-ball
noncollapse and a true larger-ball upper measure. -/
theorem radius_overlap_bound [CompactSpace M] (r : ℝ≥0) (hr : 0<r)
    (mu : Measure M) (R a b : ℝ) (ha : 0<a) (hb : 0≤b)
    (hlo : ∀ x : M, ENNReal.ofReal a ≤ mu (ball x ((r:ℝ)/4)))
    (hhi : ∀ x : M, mu (ball x (R+(r:ℝ)/4)) ≤ ENNReal.ofReal b) (x : M) :
    letI : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
    ((Finset.univ.filter (fun c : netSet (M:=M) r => dist x c.val < R)).card : ℝ) ≤ b/a := by
  classical
  let : Fintype (netSet (M:=M) r) := (netSet_finite r hr).fintype
  have hsub : (Finset.univ.filter (fun c : netSet (M:=M) r => dist x c.val < R)) ⊆
      (Finset.univ.filter (fun c : netSet (M:=M) r => dist x c.val ≤ R)) := by
    intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.le⟩
  have hh := local_vertex_packing r hr mu (ENNReal.ofReal a) hlo x R
  have hc : (((Finset.univ.filter (fun c : netSet (M:=M) r => dist x c.val < R)).card : ℕ) : ℝ≥0∞)*
      ENNReal.ofReal a ≤ mu (ball x (R+(r:ℝ)/4)) := by
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (by positivity)).trans hh
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc.trans (hhi x))
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal hb] at hreal
  exact (le_div_iff₀ ha).mpr hreal

/-- The actual total-area bound in real normalization. -/
theorem vertex_card_le_area [CompactSpace M] (r : ℝ≥0) (hr : 0<r)
    (mu : Measure M) [IsFiniteMeasure mu] (a : ℝ) (ha : 0<a)
    (hlo : ∀ x : M, ENNReal.ofReal a ≤ mu (ball x ((r:ℝ)/4))) :
    (Nat.card (netSet (M:=M) r):ℝ) ≤ (mu univ).toReal/a := by
  have hh := vertex_card_mul_volume_le r hr mu (ENNReal.ofReal a) hlo
  have hreal := ENNReal.toReal_mono (measure_ne_top mu univ) hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal ha.le] at hreal
  exact (le_div_iff₀ ha).mpr hreal

/-- Integration of the actual finite overlap count, for any nonnegative
measurable energy density. No independent energy/result measure is stored. -/
theorem overlap_lintegral_bound (r : ℝ≥0) (mu : Measure M)
    (I : Finset (netSet (M:=M) r)) (D : ℕ)
    (hD : ∀ x : M, (I.filter (fun c : netSet (M:=M) r => dist x c.val < (r:ℝ))).card ≤ D)
    (e : M → ℝ≥0∞) (he : Measurable e) :
    (∑ c∈I, ∫⁻ x in ball c.val (r:ℝ), e x ∂mu) ≤ (D:ℝ≥0∞)*(∫⁻ x, e x ∂mu) := by
  classical
  have hm (c : netSet (M:=M) r) : Measurable ((ball c.val (r:ℝ)).indicator e) :=
    he.indicator isOpen_ball.measurableSet
  calc
    _ = ∫⁻ x, ∑ c∈I, (ball c.val (r:ℝ)).indicator e x ∂mu := by
      simp_rw [← lintegral_indicator isOpen_ball.measurableSet e]
      exact (lintegral_finsetSum I (fun c _ => hm c)).symm
    _ ≤ ∫⁻ x, (D:ℝ≥0∞)*e x ∂mu := by
      apply lintegral_mono
      intro x
      have hid : (∑ c∈I, (ball c.val (r:ℝ)).indicator e x) =
          ((I.filter (fun c => dist x c.val < (r:ℝ))).card : ℝ≥0∞)*e x := by
        simp only [Set.indicator_apply,mem_ball,← Finset.sum_filter]
        simp
      change (∑ c∈I, (ball c.val (r:ℝ)).indicator e x) ≤ (D:ℝ≥0∞)*e x
      rw [hid]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD x) (by positivity)
    _ = _ := lintegral_const_mul _ he

end WP.V5.Spectral.NetLowCount
