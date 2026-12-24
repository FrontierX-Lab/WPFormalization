import Papers.WP.Proof.Local.V5Uniformization
import Papers.WP.Proof.Local.DiscHorizontalSlope
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.ChartDistance

/-! Local metric control in a global uniformizing disk. The forward and
inverse charts use the given complex diffeomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Manifold Topology
open WP.V5.Local WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

namespace WP.V5.Spectral.PlanarCutoffs.DiscMetric
open scoped _root_.Classical

variable {M : Type*} [MetricSpace M] [ChartedSpace ℂ M]
  (e : M ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ unitDisc)

def out (x : M) : ℂ := e x

def back (z : ℂ) : M :=
  e.symm (if hz : z ∈ unitDisc then ⟨z,hz⟩ else ⟨0,by
    change (0 : ℂ) ∈ ball 0 1
    simp⟩)

def extend (f : M → ℝ) (z : ℂ) : ℝ :=
  if z ∈ unitDisc then f (back e z) else 0

theorem out_mem (x : M) : out e x ∈ unitDisc := (e x).property

theorem out_continuous : Continuous (out e) :=
  continuous_subtype_val.comp e.continuous

@[simp] theorem back_val (z : unitDisc) : back e z = e.symm z := by
  simp [back,z.property]

@[simp] theorem back_out (x : M) : back e (out e x) = x := by
  unfold out
  rw [back_val,e.symm_apply_apply]

theorem out_back {z : ℂ} (hz : z ∈ unitDisc) : out e (back e z) = z := by
  change out e (back e ((⟨z,hz⟩ : unitDisc) : ℂ)) = z
  rw [back_val,out,e.apply_symm_apply]

theorem extend_out (f : M → ℝ) (x : M) : extend e f (out e x) = f x := by
  rw [extend, ite_eq_left (out_mem e x),back_out]

theorem extend_zero_outside {f : M → ℝ} (hc : HasCompactSupport f)
    {z : ℂ} (hz : z ∉ unitDisc) : ∀ᶠ y in 𝓝 z, extend e f y = 0 := by
  have ha : z ∉ out e '' tsupport f := by
    rintro ⟨x,_,rfl⟩
    exact hz (out_mem e x)
  filter_upwards [(hc.image (out_continuous e)).isClosed.isOpen_compl.mem_nhds ha] with y hy
  unfold extend
  split
  · rename_i h
    by_contra he
    exact hy ⟨back e y,subset_closure he,out_back e h⟩
  · rfl

variable [IsManifold 𝓘(ℂ) ω M] (A : CountableAtlas M)

omit [IsManifold 𝓘(ℂ) ω M] in
theorem diff_back_at (z : unitDisc) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (back e) z := by
  rw [← contMDiffAt_subtype_iff]
  simp only [back_val]
  exact e.symm.contMDiffAt

theorem forward_chart (i : ℕ) {z : ℂ} (hz : z ∈ (A.chart i).target) :
    ContDiffAt ℂ ∞ (out e ∘ (A.chart i).symm) z := by
  have h := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (A.mem_atlas i)) hz
  have ho : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (out e) := contMDiff_subtype_val.comp e.contMDiff
  exact (ho.contMDiffAt.comp z (h.of_le (by simp))).contDiffAt

theorem backward_chart (i : ℕ) {z : ℂ} (hz : z ∈ unitDisc)
    (hx : back e z ∈ (A.chart i).source) :
    ContDiffAt ℂ ∞ ((A.chart i) ∘ back e) z := by
  have h := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (A.mem_atlas i)) hx
  exact ((h.of_le (by simp)).comp z (diff_back_at e ⟨z,hz⟩)).contDiffAt

theorem pair_deriv (i : ℕ) {z : ℂ} (hz : z ∈ (A.chart i).target) :
    ‖deriv ((A.chart i) ∘ back e) (out e ((A.chart i).symm z))‖ *
      ‖deriv (out e ∘ (A.chart i).symm) z‖ = 1 := by
  let H : ℂ → ℂ := (A.chart i) ∘ back e
  let J : ℂ → ℂ := out e ∘ (A.chart i).symm
  have hJ : DifferentiableAt ℂ J z := (forward_chart e A i hz).differentiableAt (by simp)
  have hx : back e (J z) ∈ (A.chart i).source := by
    rw [show J z = out e ((A.chart i).symm z) from rfl,back_out]
    exact (A.chart i).map_target hz
  have hH : DifferentiableAt ℂ H (J z) :=
    (backward_chart e A i (out_mem e _) hx).differentiableAt (by simp)
  have he : H ∘ J =ᶠ[𝓝 z] id := by
    filter_upwards [(A.chart i).open_target.mem_nhds hz] with x h
    simp only [H,J,Function.comp_apply,back_out,(A.chart i).right_inv h,id_eq]
  have hh := (hH.hasDerivAt.comp z hJ.hasDerivAt).unique
    ((hasDerivAt_id' z).congr_of_eventuallyEq he)
  exact (norm_mul _ _).symm.trans ((congrArg norm hh).trans norm_one)

variable {A} (w : AtlasWeight M A)
  (hmet : ∀ p q, ENNReal.ofReal (dist p q) = intrinsicEDist w p q)

include hmet in
theorem chart_cost (i : ℕ) {x : M} (hx : x ∈ (A.chart i).source) :
    ∃ V ∈ 𝓝 x, ∀ p ∈ V, ∀ q ∈ V, dist p q ≤
      Real.sqrt (2 * w.weight i (A.chart i x)) * dist (A.chart i p) (A.chart i q) := by
  let c := A.chart i
  have hx' : c x ∈ c.target := c.map_source hx
  have hpos := w.positive i (c x) hx'
  have hc := (w.continuous i).continuousAt (c.open_target.mem_nhds hx')
  have hh : {y | w.weight i y < 2 * w.weight i (c x)} ∈ 𝓝 (c x) :=
    hc (gt_mem_nhds (by linarith))
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (c.open_target.mem_nhds hx') hh)
  let V := c.source ∩ c ⁻¹' ball (c x) (r/4)
  refine ⟨V,inter_mem (c.open_source.mem_nhds hx)
    ((c.continuousAt hx) (ball_mem_nhds _ (by positivity))),?_⟩
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩
  have h₁ : dist (c p) (c x) < r / 4 := hp'
  have h₂ : dist (c q) (c x) < r / 4 := hq'
  have hd : closedBall (c p) (r / 2) ⊆ closedBall (c x) r := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z (c p) (c x)).trans
      (by linarith [mem_closedBall.mp hz]))
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [hmet]
  apply original_intrinsicEDist_le_chart_dist w i hp hq (R := r/2) (by positivity)
    (by positivity)
  · exact fun z hz => (hball (hd hz)).1
  · exact fun z hz => le_of_lt (hball (hd hz)).2
  · exact (dist_triangle_right (c q) (c p) (c x)).trans (by linarith)

include hmet in
theorem local_control (i : ℕ) {z : ℂ} (hz : z ∈ unitDisc)
    (hx : back e z ∈ (A.chart i).source) (f : M → ℝ) {K : NNReal} {U : Set M}
    (hu : U ∈ 𝓝 (back e z)) (hl : LipschitzOnWith K f U) :
    ∃ W ∈ 𝓝 z, ∀ p ∈ W, ∀ q ∈ W, dist (extend e f p) (extend e f q) ≤
      ↑K * Real.sqrt (2 * w.weight i (A.chart i (back e z))) *
        dist (A.chart i (back e p)) (A.chart i (back e q)) := by
  obtain ⟨V,hV,hcost⟩ := chart_cost w hmet i hx
  have hb : ContinuousAt (back e) z := (diff_back_at e ⟨z,hz⟩).continuousAt
  refine ⟨_,inter_mem (unitDisc.isOpen.mem_nhds hz) (hb (inter_mem hu hV)),?_⟩
  rintro p ⟨hp,hp',hp''⟩ q ⟨hq,hq',hq''⟩
  rw [extend,ite_eq_left (show p ∈ unitDisc from hp),extend,
    ite_eq_left (show q ∈ unitDisc from hq),mul_assoc]
  exact (hl.dist_le_mul _ hp' _ hq').trans
    (mul_le_mul_of_nonneg_left (hcost _ hp'' _ hq'') K.coe_nonneg)

include hmet in
theorem extend_locallyLipschitz {f : M → ℝ} (hc : HasCompactSupport f)
    (hf : LocallyLipschitz f) : LocallyLipschitz (extend e f) := by
  intro z
  by_cases hz : z ∈ unitDisc
  · obtain ⟨i,hi⟩ := A.cover (back e z)
    obtain ⟨K,U,hu,hl⟩ := hf (back e z)
    obtain ⟨V,hV,hv⟩ := local_control e w hmet i hz hi f hu hl
    have hd := (backward_chart e A i hz hi).of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    obtain ⟨L,T,hT,ht⟩ := hd.exists_lipschitzOnWith
    let b : ℝ := K * Real.sqrt (2 * w.weight i (A.chart i (back e z)))
    have hb : 0 ≤ b := by unfold b; positivity
    refine ⟨⟨b * L,by positivity⟩,V ∩ T,inter_mem hV hT,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩
    change dist _ _ ≤ b * L * dist p q
    rw [mul_assoc]
    exact (hv _ hp _ hq).trans
      (mul_le_mul_of_nonneg_left (ht.dist_le_mul p hp' q hq') hb)
  · refine ⟨0,{y | extend e f y = 0},extend_zero_outside e hc hz,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    simp only [mem_ofPred_eq] at hp hq
    rw [hp,hq,dist_self]
    positivity

end WP.V5.Spectral.PlanarCutoffs.DiscMetric
