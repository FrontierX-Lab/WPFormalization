import Math.Analysis.PolygonEarMotion
import Math.Analysis.RoundedSecantArc
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact

/-! Smooth embedded rounding and finite vertex schedules on a fixed polygon time grid. -/

section

/-! Round a finite-turn polygon vertex so its velocity stays in the
literal closed segment between the two incident velocities. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff Interval

namespace WP.Spectral.RelativeGeodesic

private def vertexSlope (ε x : ℝ) : ℝ := Real.smoothTransition ((x / ε + 1) / 2)

private theorem vertexSlope_reflect (ε x : ℝ) :
    vertexSlope ε x + vertexSlope ε (-x) = 1 := by
  have h : ((-x / ε + 1) / 2) = 1 - ((x / ε + 1) / 2) := by
    rw [neg_div]; ring
  simp only [vertexSlope, h, Real.smoothTransition]
  set s := (x / ε + 1) / 2
  rw [show 1 - (1 - s) = s by ring, add_comm (expNegInvGlue (1 - s)) (expNegInvGlue s)]
  rw [← add_div, div_self (Real.smoothTransition.pos_denom s).ne']

private theorem vertexSlope_smooth (ε : ℝ) : ContDiff ℝ ∞ (vertexSlope ε) := by
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_id.div_const ε).add contDiff_const).div_const 2)

private theorem vertexSlope_zero {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ -ε) :
    vertexSlope ε x = 0 := by
  have h : x / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith)
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem vertexSlope_one {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) :
    vertexSlope ε x = 1 := by
  have h : 1 ≤ x / ε := (le_div_iff₀ hε).mpr (by linarith)
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- A smooth hinge agrees with zero on the left and with the identity on
the right, with derivative in the closed unit interval. -/
theorem exists_smooth_monotone_hinge {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ → ℝ, ContDiff ℝ ∞ d ∧ (∀ x ≤ -ε, d x = 0) ∧
      (∀ x ≥ ε, d x = x) ∧ ∀ x, deriv d x ∈ Icc 0 1 := by
  let θ := vertexSlope ε
  let d (x : ℝ) := ∫ s in -ε..x, θ s
  have hθ : ContDiff ℝ ∞ θ := vertexSlope_smooth ε
  have hc : Continuous θ := hθ.continuous
  have hd (x : ℝ) : HasDerivAt d (θ x) x := (hc.integral_hasStrictDerivAt (-ε) x).hasDerivAt
  have hEq : deriv d = θ := funext fun x => (hd x).deriv
  have hds : ContDiff ℝ ∞ d := by
    rw [show (∞ : ℕ∞ω) = ∞ + 1 by simp, contDiff_succ_iff_deriv, hEq]
    exact ⟨fun x => (hd x).differentiableAt, by simp, hθ⟩
  have hMid : d ε = ε := by
    have hFlip : (∫ s in -ε..ε, θ (-s)) = d ε := by
      simpa only [neg_neg, d] using (intervalIntegral.integral_comp_neg (a := -ε) (b := ε) θ)
    have hAdd := intervalIntegral.integral_add (μ := MeasureTheory.volume) (hc.intervalIntegrable (-ε) ε)
      ((hc.comp continuous_neg).intervalIntegrable (-ε) ε)
    change (∫ s in -ε..ε, θ s + θ (-s)) = d ε + (∫ s in -ε..ε, θ (-s)) at hAdd
    rw [hFlip] at hAdd
    have hSum : (fun s : ℝ => θ s + θ (-s)) = fun _ => (1 : ℝ) :=
      funext (vertexSlope_reflect ε)
    have hVal : (∫ _ in -ε..ε, (1 : ℝ)) = 2 * ε := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    change (∫ s in -ε..ε, (fun s : ℝ => θ s + θ (-s)) s) = d ε + d ε at hAdd
    rw [hSum, hVal] at hAdd
    linarith
  refine ⟨d, hds, ?_, ?_, ?_⟩
  · intro x hx
    unfold d
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro t ht
    exact vertexSlope_zero hε ((uIcc_of_ge hx ▸ ht).2)
  · intro x hx
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hc.intervalIntegrable (-ε) ε) (hc.intervalIntegrable ε x)
    have hTail : (∫ s in ε..x, θ s) = x - ε := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
      · simp [intervalIntegral.integral_const]
      intro t ht
      exact vertexSlope_one hε ((uIcc_of_le hx ▸ ht).1)
    change d ε + (∫ s in ε..x, θ s) = d x at hAdd
    rw [hMid, hTail] at hAdd
    linarith
  · intro x
    rw [hEq]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- This rounding uses a single positive projection whenever both sides
use it. Its displacement along a shared linear coordinate is exact,
even for a sharp corner. -/
theorem exists_convex_rounding_of_original_secant_vertex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p u v : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℝ → E, ContDiff ℝ ∞ F ∧
      (∀ t ≤ -ε, F t = p + t • u) ∧ (∀ t ≥ ε, F t = p + t • v) ∧
      (∀ t, deriv F t ∈ segment ℝ u v) ∧
      ∀ (L : E →L[ℝ] ℝ), L u = L v → ∀ t, L (F t) = L p + t * L u := by
  obtain ⟨d, hds, hdl, hdr, hdd⟩ := exists_smooth_monotone_hinge hε
  let F (t : ℝ) := p + (t • u + d t • (v - u))
  have hF : ContDiff ℝ ∞ F :=
    contDiff_const.add ((contDiff_id.smul contDiff_const).add (hds.smul contDiff_const))
  refine ⟨F, hF, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [F, hdl _ ht, zero_smul, add_zero]
  · intro t ht
    rw [show F t = p + (t • u + d t • (v - u)) from rfl, hdr _ ht]
    module
  · intro t
    have hDeriv : HasDerivAt F (u + deriv d t • (v - u)) t := by
      have hA := (hasDerivAt_id t).smul_const u
      have hB := ((hds.differentiable (by simp) t).hasDerivAt).smul_const (v - u)
      simpa only [F, Pi.add_apply, id_eq, one_smul] using (hA.add hB).const_add p
    rw [hDeriv.deriv, segment_eq_image_lineMap]
    refine ⟨deriv d t, hdd t, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    module
  · intro L he t
    simp only [F, map_add, map_smul, map_sub, he, sub_self, smul_eq_mul, mul_zero, add_zero]


end WP.Spectral.RelativeGeodesic

end

section

/-! Smooth a finite polygon chain whose vertices vary smoothly with an
outer parameter, using one fixed corner radius for the whole family. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- Each exact affine side and each local convex corner formula is
retained on its whole time piece. This choice depends smoothly on
the moving vertices jointly with the original arc parameter. -/
theorem exists_joint_smooth_convex_rounding_of_moving_secants
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℕ → ℝ) (ht : StrictMono t) (w : ℕ → ℝ → E)
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (n : ℕ)
    (ε : ℝ) (hε : 0 < ε)
    (hGap : ∀ i < n, 2 * ε < t (i + 1) - t i) :
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    ∃ (d : ℝ → ℝ) (F : ℝ × ℝ → E), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ d ∧
      (∀ x ≤ -ε, d x = 0) ∧ (∀ x ≥ ε, d x = x) ∧
      (∀ x, deriv d x ∈ Icc 0 1) ∧
      (∀ s x, x ≤ t 1 - ε → F (s, x) = A 0 s x) ∧
      (∀ s x, t n + ε ≤ x → F (s, x) = A n s x) ∧
      (∀ i < n, ∀ s x, x ∈ Icc (t i + ε) (t (i + 1) - ε) → F (s, x) = A i s x) ∧
      ∀ i < n, ∀ s x, x ∈ Icc (t (i + 1) - ε) (t (i + 1) + ε) →
        F (s, x) = A i s x + d (x - t (i + 1)) • (v (i + 1) s - v i s) := by
  obtain ⟨d, hds, hdl, hdr, hdd⟩ := exists_smooth_monotone_hinge hε
  let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
  let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
  let G (k : ℕ) : ℝ × ℝ → E := Nat.rec (fun p => A 0 p.1 p.2)
    (fun i prev p => prev p + d (p.2 - t (i + 1)) • (v (i + 1) p.1 - v i p.1)) k
  have hSucc (i : ℕ) (s x : ℝ) :
      G (i + 1) (s, x) = G i (s, x) + d (x - t (i + 1)) • (v (i + 1) s - v i s) := rfl
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) :=
    contDiff_const.smul ((hw (i + 1)).sub (hw i))
  have hG (i : ℕ) : ContDiff ℝ ∞ (G i) := by
    induction i with
    | zero =>
      exact ((hw 0).comp contDiff_fst).add
        ((contDiff_snd.sub contDiff_const).smul ((hv 0).comp contDiff_fst))
    | succ i ih =>
      exact ih.add ((hds.comp (contDiff_snd.sub contDiff_const)).smul
        (((hv (i + 1)).sub (hv i)).comp contDiff_fst))
  have hVertex (i : ℕ) (s : ℝ) : A i s (t (i + 1)) = w (i + 1) s := by
    have hNonzero := sub_ne_zero.mpr (ht (Nat.lt_succ_self i)).ne'
    dsimp only [A, v]
    rw [smul_smul, mul_inv_cancel₀ hNonzero, one_smul, add_comm, sub_add_cancel]
  have hRecenter (i : ℕ) (s x : ℝ) :
      A i s x + (x - t (i + 1)) • (v (i + 1) s - v i s) = A (i + 1) s x := by
    have hEq : A i s x = w (i + 1) s + (x - t (i + 1)) • v i s := by
      rw [← hVertex]
      dsimp only [A]
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    rw [hEq]
    change w (i + 1) s + (x - t (i + 1)) • v i s +
      (x - t (i + 1)) • (v (i + 1) s - v i s) = _
    dsimp only [A]
    module
  have hLeft (i : ℕ) (s x : ℝ) (hx : x ≤ t (i + 1) - ε) : G (i + 1) (s, x) = G i (s, x) := by
    have h : x - t (i + 1) ≤ -ε := by linarith
    rw [hSucc, hdl _ h, zero_smul, add_zero]
  have hFuture (i j : ℕ) (hij : i ≤ j) (s x : ℝ) (hx : x ≤ t (i + 1) - ε) :
      G j (s, x) = G i (s, x) := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      have h : x ≤ t (j + 1) - ε :=
        hx.trans (sub_le_sub_right (ht.monotone (Nat.succ_le_succ hij)) _)
      exact (hLeft j s x h).trans ih
  have hRight (i : ℕ) (s x : ℝ) (hx : t i + ε ≤ x) : G i (s, x) = A i s x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hOld : t i + ε ≤ x := by linarith [ht (Nat.lt_succ_self i)]
      have hNew : ε ≤ x - t (i + 1) := by linarith
      rw [hSucc, ih hOld, hdr _ hNew, hRecenter]
  refine ⟨d, G n, hG n, hds, hdl, hdr, hdd, ?_, hRight n, ?_, ?_⟩
  · intro s x hx
    exact hFuture 0 n (Nat.zero_le _) s x hx
  · intro i hi s x hx
    exact (hFuture i n hi.le s x hx.2).trans (hRight i s x hx.1)
  · intro i hi s x hx
    have hPrev : t i + ε ≤ x := by linarith [hGap i hi, hx.1]
    have hStable : G n (s, x) = G (i + 1) (s, x) := by
      by_cases h : i + 1 = n
      · rw [h]
      · apply hFuture (i + 1) n hi s x
        have hI : i + 1 < n := lt_of_le_of_ne hi h
        linarith [hGap (i + 1) hI, hx.2]
    rw [hStable, hSucc, hRight i s x hPrev]


end WP.Spectral.RelativeGeodesic

end

section

/-! Two close parameters are covered by a single original side or by
two sides and their one rounded vertex. The proximity threshold is
independent of the rounding radius. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- Close parameters meet at most one effective vertex band. In the
corner case their whole connecting time interval lies in the two adjacent
linear pieces and the indicated rounded vertex. -/
theorem nearby_polygon_parameters_one_corner_or_side
    (t : ℕ → ℝ) (_ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    {r d x y : ℝ} (hr : 0 < r) (hd : 8 * r < d)
    (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i)
    (hx : x ∈ Icc (t 0) (t (n + 1))) (hy : y ∈ Icc (t 0) (t (n + 1)))
    (hxy : x ≤ y) (hNear : y - x < d / 4) :
    (∃ i < n, Icc x y ⊆ Icc (t i + r) (t (i + 2) - r)) ∨
      y ≤ t 1 - r ∨ t n + r ≤ x ∨
      ∃ i < n, Icc x y ⊆ Icc (t i + r) (t (i + 1) - r) := by
  by_cases hHit : ∃ i < n, (Icc x y ∩ Icc (t (i + 1) - r) (t (i + 1) + r)).Nonempty
  · obtain ⟨i, hi, z, hz, hz'⟩ := hHit
    refine Or.inl ⟨i, hi, Icc_subset_Icc ?_ ?_⟩
    · linarith [hGap i hi.le, hz.2, hz'.1]
    · linarith [hGap (i + 1) (by omega), hz.1, hz'.2]
  have hNoHit (i : ℕ) (hi : i < n) (z : ℝ) (hz : z ∈ Icc x y) :
      z ∉ Icc (t (i + 1) - r) (t (i + 1) + r) :=
    fun hz' => hHit ⟨i, hi, z, hz, hz'⟩
  by_cases hFirst : y ≤ t 1 - r
  · exact Or.inr (Or.inl hFirst)
  by_cases hLast : t n + r ≤ x
  · exact Or.inr (Or.inr (Or.inl hLast))
  obtain ⟨i, hi, hCell⟩ := exists_cell_of_finite_parameter_partition t (n + 1) (by omega) x hx
  have hLeft : i ≠ 0 := by
    intro he
    subst i
    by_cases h : t 1 ≤ y
    · exact hNoHit 0 hn (t 1) ⟨hCell.2, h⟩ ⟨by linarith, by linarith⟩
    · exact hNoHit 0 hn y ⟨hxy, le_rfl⟩ ⟨le_of_not_ge hFirst, by linarith⟩
  have hi' : i < n := by
    by_contra! h
    have he : i = n := by omega
    subst i
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact hNoHit j (by omega) x ⟨le_rfl, hxy⟩ ⟨by linarith [hCell.1], le_of_not_ge hLast⟩
  have hStart : t i + r ≤ x := by
    by_contra! h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hLeft
    exact hNoHit j (by omega) x ⟨le_rfl, hxy⟩ ⟨by linarith [hCell.1], h.le⟩
  have hEnd : y ≤ t (i + 1) - r := by
    by_contra! h
    by_cases hh : t (i + 1) ≤ y
    · exact hNoHit i hi' (t (i + 1)) ⟨hCell.2, hh⟩ ⟨by linarith, by linarith⟩
    · exact hNoHit i hi' y ⟨hxy, le_rfl⟩ ⟨h.le, by linarith⟩
  exact Or.inr (Or.inr (Or.inr ⟨i, hi', Icc_subset_Icc hStart hEnd⟩))


end WP.Spectral.RelativeGeodesic

end

section

/-! The rounded chain of a simple polygon arc has a positive linear
coordinate on the window between any two sufficiently nearby parameters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

private theorem deriv_eq_on_nondegenerate_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : EqOn f g (Icc a b)) : deriv f x = deriv g x :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hab x hx)
    hf.hasDerivAt.hasDerivWithinAt (hg.hasDerivAt.hasDerivWithinAt.congr_of_mem he hx)

/-- On close parameter pairs the two incident velocities of the
embedded polygon still provide a strictly increasing shared coordinate
after convex rounding. -/
theorem exists_positive_projection_between_nearby_rounded_secant_parameters
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n) (w : ℕ → ℂ)
    (round : ℝ → ℝ) (hRound : ContDiff ℝ ∞ round)
    (hSlope : ∀ x, deriv round x ∈ Icc 0 1)
    (p f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hpInj : InjOn p (Icc (t 0) (t (n + 1))))
    {r d : ℝ} (hr : 0 < r) (hSmall : 8 * r < d)
    (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i) :
    let v (i : ℕ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) - w i)
    let A (i : ℕ) (x : ℝ) := w i + (x - t i) • v i
    (∀ i ≤ n, EqOn p (A i) (Icc (t i) (t (i + 1)))) →
    (∀ x ≤ t 1 - r, f x = A 0 x) →
    (∀ x ≥ t n + r, f x = A n x) →
    (∀ i < n, EqOn f (A i) (Icc (t i + r) (t (i + 1) - r))) →
    (∀ i < n, EqOn f (fun x => A i x + round (x - t (i + 1)) • (v (i + 1) - v i))
      (Icc (t (i + 1) - r) (t (i + 1) + r))) →
    ∀ x ∈ Icc (t 0) (t (n + 1)), ∀ y ∈ Icc (t 0) (t (n + 1)),
      x ≤ y → y - x < d / 4 → ∃ L : ℂ →L[ℝ] ℝ, ∀ z ∈ Icc x y, 0 < L (deriv f z) := by
  let v (i : ℕ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) - w i)
  let A (i : ℕ) (x : ℝ) := w i + (x - t i) • v i
  let G (i : ℕ) (x : ℝ) := A i x + round (x - t (i + 1)) • (v (i + 1) - v i)
  dsimp only
  intro hp hLeft hRight hMiddle hCorner x hx y hy hxy hNear
  have hA (i : ℕ) (z : ℝ) : HasDerivAt (A i) (v i) z := by
    simpa only [A, id_eq, one_smul] using
      ((((hasDerivAt_id z).sub_const (t i)).smul_const (v i)).const_add (w i))
  have hG (i : ℕ) (z : ℝ) : HasDerivAt (G i)
      (v i + deriv round (z - t (i + 1)) • (v (i + 1) - v i)) z := by
    have hShift : HasDerivAt (fun u : ℝ => u - t (i + 1)) 1 z :=
      (hasDerivAt_id z).sub_const (t (i + 1))
    have hRound' : HasDerivAt (fun u : ℝ => round (u - t (i + 1))) (deriv round (z - t (i + 1))) z := by
      simpa only [Function.comp_def, one_smul] using
        ((hRound.differentiable (by simp) (z - t (i + 1))).hasDerivAt.scomp z hShift)
    exact (hA i z).add (hRound'.smul_const (v (i + 1) - v i))
  have hAnchor (i : ℕ) : A i (t (i + 1)) = w (i + 1) := by
    dsimp only [A, v]
    rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (ht (Nat.lt_succ_self i)).ne'),
      one_smul, add_comm, sub_add_cancel]
  have hCenter (i : ℕ) (z : ℝ) : A i z = w (i + 1) + (z - t (i + 1)) • v i := by
    rw [← hAnchor]
    dsimp only [A]
    rw [add_assoc, ← add_smul]
    congr 2
    ring
  have hProjections (i : ℕ) (hi : i < n) :
      ∃ L : ℂ →L[ℝ] ℝ, 0 < L (v i) ∧ 0 < L (v (i + 1)) := by
    have hInj : InjOn p (Icc (t i) (t ((i + 1) + 1))) :=
      hpInj.mono (Icc_subset_Icc (ht.monotone (Nat.zero_le i))
        (ht.monotone (show (i + 1) + 1 ≤ n + 1 by omega)))
    refine exists_positive_projection_of_embedded_two_affine_edges p
      (ht (Nat.lt_succ_self i)) (ht (Nat.lt_succ_self (i + 1))) hInj (w (i + 1)) (v i) (v (i + 1)) ?_ ?_
    · intro z hz
      exact (hp i hi.le hz).trans (hCenter i z)
    · exact hp (i + 1) (by omega)
  have hSingle (i : ℕ) (hi : i ≤ n) : ∃ L : ℂ →L[ℝ] ℝ, 0 < L (v i) := by
    by_cases hh : i < n
    · obtain ⟨L, hL, _⟩ := hProjections i hh
      exact ⟨L, hL⟩
    have he : i = n := by omega
    subst i
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨L, _, hL⟩ := hProjections j (by omega)
    exact ⟨L, hL⟩
  have hDerivBox (i : ℕ) {a b z : ℝ} (hab : a < b) (hz : z ∈ Icc a b)
      (he : EqOn f (A i) (Icc a b)) : deriv f z = v i := by
    rw [deriv_eq_on_nondegenerate_Icc hab hz
      (hf.differentiable (by simp) z) (hA i z).differentiableAt he, (hA i z).deriv]
  have hFirst (z : ℝ) (hz : t 0 ≤ z) (hz' : z ≤ t 1 - r) : deriv f z = v 0 :=
    hDerivBox 0 (show t 0 - 1 < t 1 - r by linarith [hGap 0 (Nat.zero_le _)])
      ⟨by linarith, hz'⟩ (fun _ hu => hLeft _ hu.2)
  have hLast (z : ℝ) (hz : t n + r ≤ z) (hz' : z ≤ t (n + 1)) : deriv f z = v n :=
    hDerivBox n (show t n + r < t (n + 1) + 1 by linarith [hGap n le_rfl])
      ⟨hz, by linarith⟩ (fun _ hu => hRight _ hu.1)
  have hStraight (i : ℕ) (hi : i ≤ n) (z : ℝ)
      (hz : z ∈ Icc (t i + r) (t (i + 1) - r)) : deriv f z = v i := by
    by_cases hh : i < n
    · exact hDerivBox i (by linarith [hGap i hi]) hz (hMiddle i hh)
    have he : i = n := by omega
    subst i
    exact hLast z hz.1 (by linarith [hz.2])
  have hCentral (i : ℕ) (hi : i < n) (z : ℝ)
      (hz : z ∈ Icc (t (i + 1) - r) (t (i + 1) + r)) :
      deriv f z = v i + deriv round (z - t (i + 1)) • (v (i + 1) - v i) := by
    rw [deriv_eq_on_nondegenerate_Icc (by linarith : t (i + 1) - r < t (i + 1) + r) hz
      (hf.differentiable (by simp) z) (hG i z).differentiableAt (hCorner i hi),
      (hG i z).deriv]
  rcases nearby_polygon_parameters_one_corner_or_side t ht n hn hr hSmall hGap hx hy hxy hNear with
    hBoth | hStart | hEnd | hSide
  · obtain ⟨i, hi, hWindow⟩ := hBoth
    obtain ⟨L, hLi, hLj⟩ := hProjections i hi
    refine ⟨L, fun z hz => ?_⟩
    have hW := hWindow hz
    by_cases h₀ : z ≤ t (i + 1) - r
    · rwa [hStraight i hi.le z ⟨hW.1, h₀⟩]
    by_cases h₁ : t (i + 1) + r ≤ z
    · rwa [hStraight (i + 1) (by omega) z ⟨h₁, hW.2⟩]
    let k := deriv round (z - t (i + 1))
    have hk := hSlope (z - t (i + 1))
    rw [hCentral i hi z ⟨le_of_not_ge h₀, le_of_not_ge h₁⟩]
    have hBlend : L (v i + k • (v (i + 1) - v i)) =
        (1 - k) * L (v i) + k * L (v (i + 1)) := by
      simp only [map_add, map_sub, map_smul, smul_eq_mul]
      ring
    change 0 < L (v i + k • (v (i + 1) - v i))
    rw [hBlend]
    rcases eq_or_lt_of_le hk.2 with hEq | hLt
    · change k = 1 at hEq
      simpa only [hEq, sub_self, zero_mul, one_mul, zero_add] using hLj
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hLt) hLi) (mul_nonneg hk.1 hLj.le)
  · obtain ⟨L, hL⟩ := hSingle 0 (Nat.zero_le _)
    exact ⟨L, fun z hz => by rwa [hFirst z (hx.1.trans hz.1) (hz.2.trans hStart)]⟩
  · obtain ⟨L, hL⟩ := hSingle n le_rfl
    exact ⟨L, fun z hz => by rwa [hLast z (hEnd.trans hz.1) (hz.2.trans hy.2)]⟩
  · obtain ⟨i, hi, hW⟩ := hSide
    obtain ⟨L, hL⟩ := hSingle i hi.le
    exact ⟨L, fun z hz => by rwa [hStraight i hi.le z (hW hz)]⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! The convex rounding moves the written simple polygon by at most its
radius times a uniform bound for adjacent changes of secant speed. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff NNReal

namespace WP.Spectral.RelativeGeodesic

/-- The same exact piecewise formulas give a uniform approximation to the
piecewise-affine curve, including all endpoints of all rounded bands. -/
theorem norm_sub_le_of_polygon_convex_rounding
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n) (w : ℕ → ℂ)
    (round : ℝ → ℝ) (hRound : ContDiff ℝ ∞ round)
    (hSlope : ∀ x, deriv round x ∈ Icc 0 1)
    (p f : ℝ → ℂ) {r d B : ℝ} (hr : 0 < r) (hSmall : 8 * r < d) (hB : 0 ≤ B)
    (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i) (hRoundZero : round (-r) = 0) :
    let v (i : ℕ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) - w i)
    let A (i : ℕ) (x : ℝ) := w i + (x - t i) • v i
    (∀ i < n, ‖v (i + 1) - v i‖ ≤ B) →
    (∀ i ≤ n, EqOn p (A i) (Icc (t i) (t (i + 1)))) →
    (∀ x ≤ t 1 - r, f x = A 0 x) →
    (∀ x ≥ t n + r, f x = A n x) →
    (∀ i < n, EqOn f (A i) (Icc (t i + r) (t (i + 1) - r))) →
    (∀ i < n, EqOn f (fun x => A i x + round (x - t (i + 1)) • (v (i + 1) - v i))
      (Icc (t (i + 1) - r) (t (i + 1) + r))) →
    ∀ x ∈ Icc (t 0) (t (n + 1)), ‖f x - p x‖ ≤ 3 * r * B := by
  let v (i : ℕ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) - w i)
  let A (i : ℕ) (x : ℝ) := w i + (x - t i) • v i
  dsimp only
  intro hV hp hLeft hRight hMiddle hCorner x hx
  have hAnchor (i : ℕ) : A i (t (i + 1)) = w (i + 1) := by
    dsimp only [A, v]
    rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (ht (Nat.lt_succ_self i)).ne'),
      one_smul, add_comm, sub_add_cancel]
  have hRecenter (i : ℕ) (z : ℝ) : A i (t (i + 1)) + (z - t (i + 1)) • v i = A i z := by
    dsimp only [A]
    rw [add_assoc, ← add_smul]
    congr 2
    ring
  have hA (i : ℕ) (z : ℝ) :
      A i z + (z - t (i + 1)) • (v (i + 1) - v i) = A (i + 1) z := by
    rw [← hRecenter i z, hAnchor]
    dsimp only [A]
    module
  have hZeroB : 0 ≤ 3 * r * B := by positivity
  have hSame {z : ℝ} (he : f z = p z) : ‖f z - p z‖ ≤ 3 * r * B := by
    simpa only [he, sub_self, norm_zero] using hZeroB
  have hStraight (i : ℕ) (hi : i ≤ n) (z : ℝ)
      (hz : z ∈ Icc (t i + r) (t (i + 1) - r)) : f z = A i z := by
    by_cases hi' : i < n
    · exact hMiddle i hi' hz
    have he : i = n := by omega
    subst i
    exact hRight z hz.1
  have hGap' : 0 < d / 4 := by linarith
  have hLip : LipschitzWith 1 round :=
    lipschitzWith_of_nnnorm_deriv_le (hRound.differentiable (by simp)) fun z => by
      apply NNReal.coe_le_coe.mp
      rw [NNReal.coe_one]
      change ‖deriv round z‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hSlope z).1]
      exact (hSlope z).2
  have hBound (z : ℝ) (hz : z ∈ Icc (-r) r) : ‖round z‖ ≤ 2 * r := by
    have h := hLip.dist_le_mul z (-r)
    rw [hRoundZero, dist_zero_right, NNReal.coe_one, one_mul, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hz.1)] at h
    exact h.trans (by linarith [hz.2])
  rcases nearby_polygon_parameters_one_corner_or_side t ht n hn hr hSmall hGap hx hx le_rfl
    (show x - x < d / 4 by simpa only [sub_self] using hGap') with hBoth | hStart | hEnd | hSide
  · obtain ⟨i, hi, hBox⟩ := hBoth
    have hW := hBox ⟨le_rfl, le_rfl⟩
    by_cases hL : x ≤ t (i + 1) - r
    · apply hSame
      rw [hStraight i hi.le x ⟨hW.1, hL⟩, hp i hi.le ⟨by linarith [hW.1], by linarith⟩]
    by_cases hR : t (i + 1) + r ≤ x
    · apply hSame
      rw [hStraight (i + 1) (by omega) x ⟨hR, hW.2⟩,
        hp (i + 1) (by omega) ⟨by linarith, by linarith [hW.2]⟩]
    let z := x - t (i + 1)
    have hz : z ∈ Icc (-r) r := ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
    have hNorm (k : ℝ) (hk : ‖k‖ ≤ 3 * r) :
        ‖k • (v (i + 1) - v i)‖ ≤ 3 * r * B := by
      rw [norm_smul]
      exact mul_le_mul hk (hV i hi) (norm_nonneg _) (by positivity)
    have hFx : f x = A i x + round z • (v (i + 1) - v i) :=
      hCorner i hi ⟨le_of_not_ge hL, le_of_not_ge hR⟩
    by_cases hb : x ≤ t (i + 1)
    · rw [hFx, hp i hi.le ⟨by linarith [hW.1], hb⟩, add_sub_cancel_left]
      exact hNorm _ ((hBound z hz).trans (by linarith))
    · have hpX : p x = A i x + z • (v (i + 1) - v i) :=
        (hp (i + 1) (by omega) ⟨le_of_not_ge hb, by linarith [hW.2]⟩).trans (hA i x).symm
      rw [hFx, hpX, add_sub_add_left_eq_sub, ← sub_smul]
      refine hNorm _ ((norm_sub_le _ _).trans ?_)
      have hzNorm : ‖z‖ ≤ r := by rw [Real.norm_eq_abs]; exact abs_le.mpr hz
      linarith [hBound z hz]
  · exact hSame ((hLeft x hStart).trans (hp 0 (Nat.zero_le _) ⟨hx.1, by linarith⟩).symm)
  · exact hSame ((hRight x hEnd).trans (hp n le_rfl ⟨by linarith, hx.2⟩).symm)
  · obtain ⟨i, hi, hW⟩ := hSide
    have hW' := hW ⟨le_rfl, le_rfl⟩
    exact hSame ((hMiddle i hi hW').trans (hp i hi.le ⟨by linarith [hW'.1], by linarith [hW'.2]⟩).symm)


end WP.Spectral.RelativeGeodesic

end

section

/-! Uniform spatial separation of parameter pairs bounded away from the
diagonal, for a compact family of embedded arcs. -/

noncomputable section
set_option autoImplicit false

open Metric Set

namespace WP.Spectral.RelativeGeodesic

/-- A continuous compact family of pointwise injective curves has one
strictly positive separation for all sufficiently distant parameter
pairs. -/
theorem exists_uniform_separation_of_compact_arc_family
    {S T E : Type*} [TopologicalSpace S] [CompactSpace S]
    [PseudoMetricSpace T] [CompactSpace T] [MetricSpace E]
    (F : S × T → E) (hF : Continuous F)
    (hInj : ∀ s : S, Function.Injective fun x => F (s, x))
    {d : ℝ} (hd : 0 < d) :
    ∃ ε > (0 : ℝ), ∀ (s : S) (x y : T), d ≤ dist x y → ε ≤ dist (F (s, x)) (F (s, y)) := by
  let W : Set (S × (T × T)) := {p | d ≤ dist p.2.1 p.2.2}
  have hW : IsCompact W :=
    (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)).isCompact
  by_cases hNonempty : W.Nonempty
  · let G (p : S × (T × T)) := dist (F (p.1, p.2.1)) (F (p.1, p.2.2))
    have hG : Continuous G := (hF.comp (continuous_fst.prodMk continuous_snd.fst)).dist
      (hF.comp (continuous_fst.prodMk continuous_snd.snd))
    obtain ⟨p, hp, hMin⟩ := hW.exists_isMinOn hNonempty hG.continuousOn
    have hPos : 0 < G p := by
      by_contra! h
      have he : F (p.1, p.2.1) = F (p.1, p.2.2) := eq_of_dist_eq_zero (le_antisymm h dist_nonneg)
      have he' : p.2.1 = p.2.2 := hInj _ he
      have hp' : d ≤ dist p.2.1 p.2.2 := hp
      rw [he', dist_self] at hp'
      exact hd.not_ge hp'
    exact ⟨G p, hPos, fun s x y h => hMin (show (s, x, y) ∈ W from h)⟩
  · refine ⟨1, zero_lt_one, fun s x y h => ?_⟩
    exact (hNonempty ⟨(s, x, y), h⟩).elim

/-- A sufficiently close family cannot introduce collisions between
distant parameter pairs. Only the local injectivity proof remains. -/
theorem exists_uniform_far_injectivity_of_approximation
    {S T E : Type*} [TopologicalSpace S] [CompactSpace S]
    [PseudoMetricSpace T] [CompactSpace T] [MetricSpace E]
    (F : S × T → E) (hF : Continuous F)
    (hInj : ∀ s : S, Function.Injective fun x => F (s, x))
    {d : ℝ} (hd : 0 < d) :
    ∃ ε > (0 : ℝ), ∀ G : S × T → E, (∀ p, dist (G p) (F p) ≤ ε) →
      ∀ (s : S) (x y : T), d ≤ dist x y → G (s, x) ≠ G (s, y) := by
  obtain ⟨ε, hε, hSep⟩ := exists_uniform_separation_of_compact_arc_family F hF hInj hd
  refine ⟨ε / 3, by positivity, fun G hG s x y hD he => ?_⟩
  have hTriangle := dist_triangle (F (s, x)) (G (s, x)) (F (s, y))
  have h₁ := hG (s, x)
  have h₂ := hG (s, y)
  rw [dist_comm (G (s, x))] at h₁
  rw [he] at hTriangle h₁
  linarith [hSep s x y hD]


end WP.Spectral.RelativeGeodesic

end

section

/-! A compact family of genuine embedded polygon arcs has one jointly
smooth convex rounding through regular embedded arcs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Function Metric Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- Exact terminal level for the actual secant and hinge formulas.
This turns the final polygonal base-chord statement into the exact
physical radial or height coordinate after smooth rounding. -/
theorem rounded_polygon_eq_linear_level_of_vertices
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0<n)
    (w : ℕ → E) (F : ℝ → E) (round : ℝ → ℝ) (L : E →ₗ[ℝ] ℝ) (level : ℝ)
    {r d : ℝ} (hr : 0<r) (hd : 8*r<d) (hGap : ∀ i≤n, d≤t (i+1)-t i)
    (hVertices : ∀ i≤n+1, L (w i)=level) :
    let v (i : ℕ) := (t (i+1)-t i)⁻¹ • (w (i+1)-w i)
    let A (i : ℕ) (x : ℝ) := w i+(x-t i) • v i
    (∀ x, x≤t 1-r → F x=A 0 x) →
    (∀ x, t n+r≤x → F x=A n x) →
    (∀ i<n, ∀ x, x∈Icc (t i+r) (t (i+1)-r) → F x=A i x) →
    (∀ i<n, ∀ x, x∈Icc (t (i+1)-r) (t (i+1)+r) →
      F x=A i x+round (x-t (i+1)) • (v (i+1)-v i)) →
    ∀ x∈Icc (t 0) (t (n+1)), L (F x)=level := by
  let v (i : ℕ) := (t (i+1)-t i)⁻¹ • (w (i+1)-w i)
  let A (i : ℕ) (x : ℝ) := w i+(x-t i) • v i
  dsimp only
  intro hLeft hRight hMiddle hCorner x hx
  have hZero (i : ℕ) (hi : i≤n) : L (v i)=0 := by
    simp [v,hVertices i (by omega),hVertices (i+1) (by omega)]
  have hAffine (i : ℕ) (hi : i≤n) : L (A i x)=level := by
    simp [A,hVertices i (by omega),hZero i hi]
  have hSide (i : ℕ) (hi : i≤n) (hx' : x∈Icc (t i+r) (t (i+1)-r)) : L (F x)=level := by
    by_cases h : i<n
    · exact (congrArg L (hMiddle i h x hx')).trans (hAffine i hi)
    · have he : i=n := by omega
      subst i
      exact (congrArg L (hRight x hx'.1)).trans (hAffine n le_rfl)
  rcases nearby_polygon_parameters_one_corner_or_side t ht n hn hr hd hGap hx hx le_rfl
    (by rw [sub_self]; linarith) with ⟨i,hi,hWindow⟩ | hStart | hEnd | ⟨i,hi,hWindow⟩
  · have hI := hWindow ⟨le_rfl,le_rfl⟩
    by_cases hL : x≤t (i+1)-r
    · exact hSide i hi.le ⟨hI.1,hL⟩
    by_cases hR : t (i+1)+r≤x
    · exact hSide (i+1) (by omega) ⟨hR,hI.2⟩
    rw [hCorner i hi x ⟨le_of_not_ge hL,le_of_not_ge hR⟩,map_add,map_smul,map_sub,
      hAffine i hi.le,hZero i hi.le,hZero (i+1) (by omega),sub_self,smul_zero,add_zero]
  · exact (congrArg L (hLeft x hStart)).trans (hAffine 0 (Nat.zero_le n))
  · exact (congrArg L (hRight x hEnd)).trans (hAffine n le_rfl)
  · exact hSide i hi.le (hWindow ⟨le_rfl,le_rfl⟩)

/-- One choice of corner radius gives a regular embedded smoothing for
every member of a compact family, without restricting the turning
angles. Each fixed external affine germ is kept exactly. -/
theorem exists_smooth_regular_rounding_of_embedded_polygon_arc_family_preserving_linear_levels
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℝ → ℂ) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (p : unitInterval → ℝ → ℂ)
    (hp : ∀ s : unitInterval, InjOn (p s) (Icc (t 0) (t (n + 1))))
    (hpCont : Continuous (fun q : unitInterval × Icc (t 0) (t (n + 1)) => p q.1 q.2))
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i) :
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    (∀ i ≤ n, ∀ s : unitInterval, EqOn (p s) (A i s.val) (Icc (t i) (t (i + 1)))) →
    ∃ r > (0 : ℝ), ∃ F : ℝ × ℝ → ℂ,
      8 * r < d ∧ ContDiff ℝ ∞ F ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)), ‖F (s.val, x) - p s x‖ ≤ η) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc (t 0) (t (n + 1)))) ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)),
        deriv (fun z => F (s.val, z)) x ≠ 0) ∧
      (∀ s x, x ≤ t 1 - r → F (s, x) = A 0 s x) ∧
      (∀ s x, t n + r ≤ x → F (s, x) = A n s x) ∧
      (∀ i < n, ∀ s x, x ∈ Icc (t i + r) (t (i + 1) - r) → F (s, x) = A i s x) ∧
      ∀ (s : ℝ) (L : ℂ →ₗ[ℝ] ℝ) (level : ℝ),
        (∀ i ≤ n+1, L (w i s) = level) → ∀ x ∈ Icc (t 0) (t (n+1)), L (F (s,x)) = level := by
  let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
  let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
  dsimp only
  intro hP
  let J := Icc (t 0) (t (n + 1))
  let I := unitInterval
  let P (q : I × J) := p q.1 q.2
  have hPInj (s : I) : Injective (fun x : J => P (s, x)) := by
    intro x y he
    exact Subtype.ext (hp s x.prop y.prop he)
  obtain ⟨δ, hδ, hFar⟩ := exists_uniform_far_injectivity_of_approximation P hpCont hPInj
    (show 0 < d / 4 by positivity)
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) :=
    (show ContDiff ℝ ∞ (fun _ : ℝ => (t (i + 1) - t i)⁻¹) from contDiff_const).smul
      ((hw (i + 1)).sub (hw i))
  have hVBound (m : ℕ) : ∃ B ≥ (1 : ℝ),
      ∀ i < m, ∀ s : I, ‖v (i + 1) s.val - v i s.val‖ ≤ B := by
    induction m with
    | zero => exact ⟨1, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      obtain ⟨B, hB, hOld⟩ := ih
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        (((hv (m + 1)).sub (hv m)).continuous.continuousOn)
      refine ⟨max B C, hB.trans (le_max_left _ _), fun i hi s => ?_⟩
      by_cases he : i = m
      · subst i
        exact (hC _ s.prop).trans (le_max_right _ _)
      exact (hOld i (by omega) s).trans (le_max_left _ _)
  obtain ⟨B, hB, hVel⟩ := hVBound n
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let τ := min η δ
  let r := min (d / 16) (τ / (3 * B))
  have hr : 0 < r := lt_min (by positivity) (div_pos (lt_min hη hδ) (by positivity))
  have hr₀ : r ≤ d / 16 := min_le_left _ _
  have hrSmall : 8 * r < d := by linarith
  have hGap' (i : ℕ) (hi : i < n) : 2 * r < t (i + 1) - t i := by linarith [hGap i hi.le]
  have hrB₀ : r ≤ τ / (3 * B) := min_le_right _ _
  have hrB : 3 * r * B ≤ τ := by
    linarith [(le_div_iff₀ (show 0 < 3 * B by positivity)).mp hrB₀]
  obtain ⟨round, F, hF, hRound, hRoundL, _, hSlope, hLeft, hRight, hMiddle, hCorner⟩ :=
    exists_joint_smooth_convex_rounding_of_moving_secants t ht w hw n r hr hGap'
  have hClose (s : I) (x : ℝ) (hx : x ∈ J) : ‖F (s.val, x) - p s x‖ ≤ τ := by
    exact (norm_sub_le_of_polygon_convex_rounding t ht n hn (fun i => w i s.val)
      round hRound hSlope (p s) (fun z => F (s.val, z)) hr hrSmall hB'.le hGap
      (hRoundL _ le_rfl) (fun i hi => hVel i hi s) (fun i hi => hP i hi s)
      (hLeft s.val) (hRight s.val) (fun i hi z hz => hMiddle i hi s.val z hz)
      (fun i hi z hz => hCorner i hi s.val z hz) x hx).trans hrB
  let Q (q : I × J) := F (q.1.val, q.2.val)
  have hBound : ∀ q : I × J, dist (Q q) (P q) ≤ δ := by
    intro q
    exact (dist_eq_norm (Q q) (P q)).trans_le
      ((hClose q.1 q.2 q.2.prop).trans (min_le_right _ _))
  have hNear (s : I) (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) (hδ' : y - x < d / 4) :
      ∃ L : ℂ →L[ℝ] ℝ, ∀ z ∈ Icc x y, 0 < L (deriv (fun u => F (s.val, u)) z) := by
    exact exists_positive_projection_between_nearby_rounded_secant_parameters t ht n hn (fun i => w i s.val)
      round hRound hSlope (p s) (fun z => F (s.val, z))
      (hF.comp (contDiff_const.prodMk contDiff_id)) (hp s) hr hrSmall hGap
      (fun i hi => hP i hi s) (hLeft s.val) (hRight s.val)
      (fun i hi z hz => hMiddle i hi s.val z hz) (fun i hi z hz => hCorner i hi s.val z hz)
      x hx y hy hxy hδ'
  have hOrder (s : I) (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
      F (s.val, x) ≠ F (s.val, y) := by
    by_cases hD : d / 4 ≤ y - x
    · let xx : J := ⟨x, hx⟩
      let yy : J := ⟨y, hy⟩
      have hD' : d / 4 ≤ dist xx yy := by
        change d / 4 ≤ dist x y
        rw [dist_comm x y, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
        exact hD
      exact hFar Q hBound s xx yy hD'
    obtain ⟨L, hL⟩ := hNear s x y hx hy hxy.le (lt_of_not_ge hD)
    let R (u : ℝ) := F (s.val, u)
    have hr' : ContDiff ℝ ∞ R := hF.comp (contDiff_const.prodMk contDiff_id)
    have hMono : StrictMonoOn (L ∘ R) (Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (L.continuous.comp hr'.continuous).continuousOn
      intro z hz
      have hz' := (L.hasFDerivAt.comp_hasDerivAt z (hr'.differentiable (by simp) z).hasDerivAt).deriv
      rw [hz']
      exact hL z (interior_subset hz)
    intro he
    exact (hMono ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy).ne (congrArg L he)
  refine ⟨r, hr, F, hrSmall, hF, fun s x hx => (hClose s x hx).trans (min_le_left _ _), ?_, ?_,
    hLeft, hRight, hMiddle, ?_⟩
  · intro s x hx y hy he
    rcases lt_trichotomy x y with hl | hh | hg
    · exact (hOrder s x y hx hy hl he).elim
    · exact hh
    · exact (hOrder s y x hy hx hg he.symm).elim
  · intro s x hx he
    obtain ⟨L, hL⟩ := hNear s x x hx hx le_rfl (by rw [sub_self]; positivity)
    have h := hL x ⟨le_rfl, le_rfl⟩
    rw [he, map_zero] at h
    exact (lt_irrefl _ h).elim

  · intro s L level hLevel
    exact rounded_polygon_eq_linear_level_of_vertices t ht n hn (fun i => w i s) (fun x => F (s,x)) round L level
      hr hrSmall hGap hLevel (hLeft s) (hRight s) (fun i hi x hx => hMiddle i hi s x hx)
      (fun i hi x hx => hCorner i hi s x hx)

/-- Smooth a regular polygonal family with the same affine endpoint germs. -/
theorem exists_smooth_regular_rounding_of_embedded_polygon_arc_family
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℝ → ℂ) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (p : unitInterval → ℝ → ℂ)
    (hp : ∀ s : unitInterval, InjOn (p s) (Icc (t 0) (t (n + 1))))
    (hpCont : Continuous (fun q : unitInterval × Icc (t 0) (t (n + 1)) => p q.1 q.2))
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i) :
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    (∀ i ≤ n, ∀ s : unitInterval, EqOn (p s) (A i s.val) (Icc (t i) (t (i + 1)))) →
    ∃ r > (0 : ℝ), ∃ F : ℝ × ℝ → ℂ,
      8 * r < d ∧ ContDiff ℝ ∞ F ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)), ‖F (s.val, x) - p s x‖ ≤ η) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc (t 0) (t (n + 1)))) ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)),
        deriv (fun z => F (s.val, z)) x ≠ 0) ∧
      (∀ s x, x ≤ t 1 - r → F (s, x) = A 0 s x) ∧
      (∀ s x, t n + r ≤ x → F (s, x) = A n s x) ∧
      ∀ i < n, ∀ s x, x ∈ Icc (t i + r) (t (i + 1) - r) → F (s, x) = A i s x := by
  dsimp only
  intro hP
  obtain ⟨r,hr,F,hrD,hF,hClose,hSimple,hReg,hLeft,hRight,hMiddle,_⟩ :=
    exists_smooth_regular_rounding_of_embedded_polygon_arc_family_preserving_linear_levels t ht n hn w hw p hp hpCont hd hη hGap hP
  exact ⟨r,hr,F,hrD,hF,hClose,hSimple,hReg,hLeft,hRight,hMiddle⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! The written piecewise affine arc of finite moving coordinates is
continuous jointly through all vertices and ambient times. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- Keep the original break times while making the piecewise affine
curve continuous jointly in the positions of all moving vertices. -/
theorem exists_continuous_parametric_polyline
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℕ → ℝ) (ht : StrictMono t) (w : ℕ → ℝ → E)
    (hw : ∀ i, Continuous (w i)) (n : ℕ) :
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    ∃ P : ℝ × ℝ → E, Continuous P ∧
      (∀ s x, x ≤ t 0 → P (s, x) = A 0 s x) ∧
      (∀ s x, t (n + 1) ≤ x → P (s, x) = A n s x) ∧
      ∀ i ≤ n, ∀ s x, x ∈ Icc (t i) (t (i + 1)) → P (s,x) = A i s x := by
  let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
  let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
  let G (k : ℕ) : ℝ × ℝ → E := Nat.rec (fun p => A 0 p.1 p.2)
    (fun i prev p => prev p + max 0 (p.2 - t (i + 1)) • (v (i + 1) p.1 - v i p.1)) k
  have hSucc (i : ℕ) (s x : ℝ) :
      G (i + 1) (s, x) = G i (s, x) + max 0 (x - t (i + 1)) • (v (i + 1) s - v i s) := rfl
  have hv (i : ℕ) : Continuous (v i) :=
    continuous_const.smul ((hw (i + 1)).sub (hw i))
  have hCont (i : ℕ) : Continuous (G i) := by
    induction i with
    | zero =>
      exact ((hw 0).comp continuous_fst).add
        ((continuous_snd.sub continuous_const).smul ((hv 0).comp continuous_fst))
    | succ i ih =>
      exact ih.add ((continuous_const.max (continuous_snd.sub continuous_const)).smul
        (((hv (i + 1)).sub (hv i)).comp continuous_fst))
  have hVertex (i : ℕ) (s : ℝ) : A i s (t (i + 1)) = w (i + 1) s := by
    have hh := sub_ne_zero.mpr (ht (Nat.lt_succ_self i)).ne'
    dsimp only [A, v]
    rw [smul_smul, mul_inv_cancel₀ hh, one_smul, add_comm, sub_add_cancel]
  have hRecenter (i : ℕ) (s x : ℝ) :
      A i s x + (x - t (i + 1)) • (v (i + 1) s - v i s) = A (i + 1) s x := by
    have hEq : A i s x = w (i + 1) s + (x - t (i + 1)) • v i s := by
      rw [← hVertex]
      dsimp only [A]
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    rw [hEq]
    dsimp only [A]
    module
  have hLeft (i : ℕ) (s x : ℝ) (hx : x ≤ t (i + 1)) : G (i + 1) (s,x) = G i (s,x) := by
    rw [hSucc, max_eq_left (sub_nonpos.mpr hx), zero_smul, add_zero]
  have hFuture (i j : ℕ) (hij : i ≤ j) (s x : ℝ) (hx : x ≤ t (i + 1)) :
      G j (s,x) = G i (s,x) := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      exact (hLeft j s x (hx.trans (ht.monotone (Nat.succ_le_succ hij)))).trans ih
  have hRight (i : ℕ) (s x : ℝ) (hx : t i ≤ x) : G i (s,x) = A i s x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hx₀ : t i ≤ x := (ht (Nat.lt_succ_self i)).le.trans hx
      rw [hSucc, ih hx₀, max_eq_right (sub_nonneg.mpr hx), hRecenter]
  refine ⟨G n, hCont n, ?_, ?_, ?_⟩
  · intro s x hx
    exact hFuture 0 n (Nat.zero_le _) s x (hx.trans (ht Nat.zero_lt_one).le)
  · intro s x hx
    exact hRight n s x ((ht (Nat.lt_succ_self _)).le.trans hx)
  · intro i hi s x hx
    exact (hFuture i n hi s x hx.2).trans (hRight i s x hx.1)


end WP.Spectral.RelativeGeodesic

end

section

/-! Smooth time splicing of finitely many literal affine vertex motions.
Every stage can use the same original arc parameter. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- A finite schedule of polygon vertices admits a jointly synchronized
smooth interpolation, equal to the specified vertex at every stage. -/
theorem exists_smooth_finite_vertex_schedule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : ℕ → ℕ → E) (m : ℕ) :
    ∃ w : ℕ → ℝ → E, (∀ j, ContDiff ℝ ∞ (w j)) ∧
      (∀ j s, s ≤ 0 → w j s = W 0 j) ∧
      (∀ j s, (m : ℝ) ≤ s → w j s = W m j) ∧
      (∀ i < m, ∀ j s, s ∈ Icc (i : ℝ) ((i : ℝ) + 1) →
        w j s = W i j + Real.smoothTransition (s - i) • (W (i + 1) j - W i j)) ∧
      ∀ j, (∀ i ≤ m, W i j = W 0 j) → ∀ s, w j s = W 0 j := by
  let G (k : ℕ) : ℕ → ℝ → E := Nat.rec (fun j _ => W 0 j)
    (fun i prev j s => prev j s + Real.smoothTransition (s - i) • (W (i + 1) j - W i j)) k
  have hSucc (i j : ℕ) (s : ℝ) :
      G (i + 1) j s = G i j s + Real.smoothTransition (s - i) • (W (i + 1) j - W i j) := rfl
  have hG (k j : ℕ) : ContDiff ℝ ∞ (G k j) := by
    induction k with
    | zero => exact contDiff_const
    | succ i ih =>
      exact ih.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const)
  have hPast (i j : ℕ) (s : ℝ) (hi : (i : ℝ) ≤ s) : G i j s = W i j := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hS : 1 ≤ s - i := by rw [Nat.cast_succ] at hi; linarith
      have hI : (i : ℝ) ≤ s := by linarith
      rw [hSucc, ih hI, Real.smoothTransition.one_of_one_le hS, one_smul, add_sub_cancel]
  have hFuture (i k : ℕ) (hik : i ≤ k) (j : ℕ) (s : ℝ) (hs : s ≤ i) : G k j s = G i j s := by
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k hik ih =>
      have hS : s - k ≤ 0 := sub_nonpos.mpr (hs.trans (by exact_mod_cast hik))
      rw [hSucc, Real.smoothTransition.zero_of_nonpos hS, zero_smul, add_zero, ih]
  refine ⟨G m, hG m, ?_, hPast m, ?_, ?_⟩
  · intro j s hs
    exact hFuture 0 m (Nat.zero_le _) j s (by simpa using hs)
  · intro i hi j s hs
    have hS : s ≤ (↑(i + 1) : ℝ) := by exact_mod_cast hs.2
    rw [hFuture (i + 1) m hi j s hS, hSucc, hPast i j s hs.1]
  · intro j hSame s
    have hFix (k : ℕ) (hk : k ≤ m) : G k j s = W 0 j := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [hSucc, ih (Nat.le_of_succ_le hk), hSame (k + 1) hk,
          hSame k (Nat.le_of_succ_le hk), sub_self, smul_zero, add_zero]
    exact hFix m le_rfl


end WP.Spectral.RelativeGeodesic

end
