import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryHarmonic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryHolomorphic

/-! A nonnegative pluriharmonic pole along the nodal curves of the actual compact atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Boundary

open ComplexEtale Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves

variable {d : ℕ}
local notation "V" => RealModel d
local notation "J" => rotation d
local notation "c" => complexify d

private theorem product_analytic {F : Model d → Model d} {x : Model d}
    (hf : AnalyticAt ℂ F x) (s : Finset (Fin d)) :
    AnalyticAt ℂ (fun z => ∏ j ∈ s, F z j) x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (((ContinuousLinearMap.proj j : Model d →L[ℂ] ℂ).analyticAt _).comp hf).mul ih

private theorem log_pole {U : Set V} {p : V} {f : Model d → ℂ}
    (hf : AnalyticAt ℂ f (c p)) (hu : ∀ᶠ x in 𝓝 p, x ∈ U ↔ f (c x) ≠ 0) :
    ∃ t : V → ℝ, ∀ᶠ x in 𝓝 p,
      (x ∈ U → 0 ≤ t x ∧ ContDiffAt ℝ ∞ t x ∧
        ∀ u, dir u (dir u t) x + dir (J u) (dir (J u) t) x = 0) ∧
      (x ∉ U → Tendsto t (𝓝[U] x) atTop) := by
  let m := ‖f (c p)‖ + 1
  have hm : 0 < m := by unfold m; positivity
  let g (z : Model d) := f z / (m : ℂ)
  have hg : AnalyticAt ℂ g (c p) := hf.div_const
  have hl : ‖g (c p)‖ < 1 := by
    unfold g
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le,
      div_lt_one hm]
    exact lt_add_one _
  have hh : ∀ᶠ x in 𝓝 p, x ∈ U ↔ g (c x) ≠ 0 := by
    filter_upwards [hu] with x hx
    simp [g, hx, hm.ne']
  let r : V → ℝ := fun y => Real.log (‖g (c y)‖ ^ 2)
  refine ⟨-r, ?_⟩
  filter_upwards [hh.eventually_nhds, (complexify d).continuousAt.eventually
    hg.eventually_analyticAt, (complexify d).continuousAt.eventually
    (hg.continuousAt.norm.eventually (gt_mem_nhds hl))] with x hx ha hb
  have hs : ContDiffAt ℝ ∞ (fun y => g (c y)) x :=
    (ha.contDiffAt.restrict_scalars ℝ).comp x (complexify d).contDiff.contDiffAt
  constructor
  · intro h
    have hn := hx.self_of_nhds.mp h
    have hn' := norm_ne_zero_iff.mpr hn
    refine ⟨neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) (pow_le_one₀
      (norm_nonneg _) hb.le)), ((hs.norm_sq ℝ).log (pow_ne_zero _ hn')).neg, ?_⟩
    intro u
    have he (v : V) (w : V → ℝ) : dir v (-w) = -dir v w := by
      funext y
      simp [dir, fderiv_neg]
    rw [he, he, he, he, Pi.neg_apply, Pi.neg_apply, ← neg_add, neg_eq_zero]
    exact log_harmonic ha hn u
  · intro h
    have hz : g (c x) = 0 := by simpa using mt hx.self_of_nhds.mpr h
    have he : Tendsto (fun y => ‖g (c y)‖ ^ 2) (𝓝[U] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc := ((hs.continuousAt.norm.pow 2).tendsto).mono_left
          (nhdsWithin_le_nhds (s := U))
        change Tendsto ((fun x => ‖g (c x)‖) ^ 2) (𝓝[U] x) (𝓝 0)
        simpa [hz] using hc
      filter_upwards [self_mem_nhdsWithin, hx.filter_mono nhdsWithin_le_nhds] with y hy h'
      exact pow_pos (norm_pos_iff.mpr (h'.mp hy)) _
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp he)

variable {g n : ℕ}
local notation "D" => WP.dimension g n

theorem local_pole (h : 2 < 2 * g + n) (i : Index (families h)) (p : RealModel D)
    (hp : p ∈ (charts h).C.chart i) :
    ∃ t : RealModel D → ℝ, ∀ᶠ x in 𝓝 p,
      (x ∈ smoothOpen h i → 0 ≤ t x ∧ ContDiffAt ℝ ∞ t x ∧
        ∀ u, dir u (dir u t) x + dir (rotation D u) (dir (rotation D u) t) x = 0) ∧
      (x ∉ smoothOpen h i → Tendsto t (𝓝[smoothOpen h i] x) atTop) := by
  obtain ⟨C, F, ha, he⟩ := Poincare.holomorphic_adapted h i p hp
  apply log_pole (product_analytic ha C.axes)
  filter_upwards [C.exact_locus] with y hy
  simp only [hy, he, Function.comp_apply, Finset.prod_ne_zero_iff]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Boundary
