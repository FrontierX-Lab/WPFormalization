import Papers.WP.Proof.Analysis.BesselDictionary
import Papers.WP.Proof.Analysis.BesselODE
import Mathlib.Order.SuccPred.LinearLocallyFinite

noncomputable section
set_option autoImplicit false
open Set Filter WP
open scoped Topology

namespace WP.V5.FoundationsClassical

/-- A real equation u'' = -exp(x) u cannot have a positive solution on a
whole tail. Either u' is negative somewhere and remains bounded above by
that value, or u eventually has a positive lower bound and forces u' down. -/
private theorem not_positive_tail {u v : ℝ → ℝ} (a : ℝ) (ha : 0 ≤ a)
    (du : ∀ x, HasDerivAt u (v x) x)
    (dv : ∀ x, HasDerivAt v (-Real.exp x * u x) x)
    (hu : ∀ x ≥ a, 0 < u x) : False := by
  have uDiff : Differentiable ℝ u := fun x => (du x).differentiableAt
  have vDiff : Differentiable ℝ v := fun x => (dv x).differentiableAt
  have vAnti : AntitoneOn v (Ici a) :=
    antitoneOn_of_deriv_nonpos (convex_Ici a) vDiff.continuous.continuousOn
      vDiff.differentiableOn (fun x hx => by
        rw [(dv x).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos x).le)
          (hu x (interior_subset hx)).le)
  have vNonneg (b : ℝ) (hb : a ≤ b) : 0 ≤ v b := by
    by_contra! hneg
    let y := b + (u b + 1) / (-v b)
    have hy : b ≤ y := le_add_of_nonneg_right (div_nonneg (by linarith [hu b hb]) (by linarith))
    have h := (convex_Ici b).image_sub_le_mul_sub_of_deriv_le uDiff.continuous.continuousOn
      uDiff.differentiableOn (C := v b)
      (fun x hx => by
        rw [(du x).deriv]
        have hbx : b ≤ x := interior_subset hx
        exact vAnti hb (hb.trans hbx) hbx)
      b self_mem_Ici y hy hy
    have hcalc : v b * (y - b) = -(u b + 1) := by
      dsimp [y]
      rw [add_sub_cancel_left]
      field_simp [ne_of_lt hneg]
    rw [hcalc] at h
    linarith [hu y (hb.trans hy)]
  have uMono : MonotoneOn u (Ici a) :=
    monotoneOn_of_deriv_nonneg (convex_Ici a) uDiff.continuous.continuousOn
      uDiff.differentiableOn (fun x hx => by rw [(du x).deriv]; exact vNonneg x (interior_subset hx))
  let y := a + (v a + 1) / u a
  have h0 := hu a le_rfl
  have hy : a ≤ y := le_add_of_nonneg_right
    (div_nonneg (by linarith [vNonneg a le_rfl]) h0.le)
  have h := (convex_Ici a).image_sub_le_mul_sub_of_deriv_le vDiff.continuous.continuousOn
    vDiff.differentiableOn (C := -u a)
    (fun x hx => by
      rw [(dv x).deriv, neg_mul, neg_le_neg_iff]
      have hax : a ≤ x := interior_subset hx
      have he : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr (ha.trans hax)
      calc
        u a ≤ u x := uMono self_mem_Ici hax hax
        _ = 1 * u x := (one_mul _).symm
        _ ≤ Real.exp x * u x := mul_le_mul_of_nonneg_right he (hu x hax).le)
    a self_mem_Ici y hy hy
  have hcalc : -u a * (y - a) = -(v a + 1) := by
    dsimp [y]
    rw [add_sub_cancel_left]
    field_simp [h0.ne']
  rw [hcalc] at h
  linarith [vNonneg y hy]

theorem besselJ0_positive_zeros_unbounded (M : ℝ) :
    ∃ z : ℝ, max 0 M < z ∧ besselJ₀ z = 0 := by
  let u : ℝ → ℝ := fun x => (iteratedDeriv 1 X (Real.exp x : ℂ)).re
  let v : ℝ → ℝ := fun x => Real.exp x * (iteratedDeriv 2 X (Real.exp x : ℂ)).re
  have jet (k : ℕ) (x : ℝ) :
      HasDerivAt (fun t : ℝ => (iteratedDeriv k X (Real.exp t : ℂ)).re)
        ((iteratedDeriv (k + 1) X (Real.exp x : ℂ)).re * Real.exp x) x := by
    have hr := (iteratedDeriv_X_differentiable k (Real.exp x : ℂ)).hasDerivAt.real_of_complex
    simpa only [Function.comp_def, ← iteratedDeriv_succ] using
      hr.comp x (Real.hasDerivAt_exp x)
  have du (x : ℝ) : HasDerivAt u (v x) x := by
    simpa [u, v, mul_comm] using jet 1 x
  have dv (x : ℝ) : HasDerivAt v (-Real.exp x * u x) x := by
    have hh := (Real.hasDerivAt_exp x).mul (jet 2 x)
    convert hh using 1
    have he := congrArg Complex.re (WP.Analysis.X_complex_ode_iterated 1 (Real.exp x : ℂ))
    simp only [Nat.reduceAdd, Nat.cast_one, one_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.zero_re] at he
    dsimp [u]
    have hm := congrArg (fun y : ℝ => Real.exp x * y) he
    rw [mul_zero] at hm
    nlinarith only [hm]
  by_contra! hn
  let b := max 0 (Real.log ((max 0 M + 1)^2))
  have hb : 0 ≤ b := le_max_left _ _
  have hpos (t : ℝ) (ht : b ≤ t) : max 0 M < 2 * Real.sqrt (Real.exp t) := by
    have hp : 0 < (max 0 M + 1)^2 := sq_pos_of_pos (by linarith [le_max_left 0 M])
    have hx := Real.exp_le_exp.mpr ((le_max_right 0 (Real.log ((max 0 M + 1)^2))).trans ht)
    rw [Real.exp_log hp] at hx
    have hs := Real.sqrt_le_sqrt hx
    rw [Real.sqrt_sq (by linarith [le_max_left 0 M])] at hs
    linarith [le_max_left 0 M]
  have hne (t : ℝ) (ht : b ≤ t) : u t ≠ 0 := by
    intro h
    have hr : iteratedDeriv 1 X (Real.exp t : ℂ) = 0 := by
      apply Complex.ext
      · simpa [u] using h
      · simpa using iteratedDeriv_X_im_ofReal 1 (Real.exp t)
    apply hn _ (hpos t ht)
    rw [WP.Analysis.besselJ0_eq_X_deriv_square]
    have he : (((2 * Real.sqrt (Real.exp t) : ℝ) : ℂ))^2 / 4 = (Real.exp t : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_div]
      congr 1
      nlinarith [Real.sq_sqrt (Real.exp_pos t).le]
    rw [he, ← iteratedDeriv_one, hr]
  rcases lt_or_gt_of_ne (hne b le_rfl) with hneg | hpos'
  · refine not_positive_tail b hb (fun x => (du x).neg) (fun x => ?_) (fun x hx => ?_)
    · convert (dv x).neg using 1 <;> simp only [Pi.neg_apply] <;> ring
    · by_contra! h
      simp only [Pi.neg_apply] at h
      have hs := (convex_Ici b).isPreconnected.image u
        (fun x _ => (du x).continuousAt.continuousWithinAt)
      obtain ⟨t, ht, he⟩ := hs.ordConnected.out
        (mem_image_of_mem u (self_mem_Ici : b ∈ Ici b)) (mem_image_of_mem u hx)
        (show (0 : ℝ) ∈ Icc (u b) (u x) from ⟨hneg.le, neg_nonpos.mp h⟩)
      exact hne t ht he
  · refine not_positive_tail b hb du dv (fun x hx => ?_)
    by_contra! h
    have hs := (convex_Ici b).isPreconnected.image u
      (fun x _ => (du x).continuousAt.continuousWithinAt)
    obtain ⟨t, ht, he⟩ := hs.ordConnected.out (mem_image_of_mem u hx)
      (mem_image_of_mem u (self_mem_Ici : b ∈ Ici b))
      (show (0 : ℝ) ∈ Icc (u x) (u b) from ⟨h, hpos'.le⟩)
    exact hne t ht he

/-- Enumerate a nonzero entire function's unbounded positive real zeros. -/
theorem positive_real_zero_enumeration (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hzero : f 0 ≠ 0)
    (hunbounded : ∀ M : ℝ, ∃ z : ℝ, max 0 M < z ∧ f z = 0) :
    ∃ ξ : ℕ → ℝ, StrictMono ξ ∧ (∀ j, 0 < ξ j) ∧
      (∀ x : ℝ, 0 < x → (f (x : ℂ) = 0 ↔ ∃ j, x = ξ j)) := by
  let S : Set ℝ := {x | 0 < x ∧ f (x : ℂ) = 0}
  have hSclosed : IsClosed S := by
    have he : S = Ici 0 ∩ {x : ℝ | f (x : ℂ) = 0} := by
      ext x
      constructor
      · exact fun h => ⟨h.1.le, h.2⟩
      · intro h
        refine ⟨lt_of_le_of_ne h.1 ?_, h.2⟩
        intro heq
        have hx : x = 0 := heq.symm
        have hz : f (x : ℂ) = 0 := h.2
        rw [hx, Complex.ofReal_zero] at hz
        exact hzero hz
    rw [he]
    exact isClosed_Ici.inter (isClosed_eq
      (hf.continuous.comp Complex.continuous_ofReal) continuous_const)
  have hc : IsDiscrete {z : ℂ | f z = 0} := by
    have ha : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
    rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
    · exact (hzero (h (show (0 : ℂ) ∈ univ from trivial))).elim
    · have hd := isDiscrete_of_codiscreteWithin (U := (univ : Set ℂ))
        (s := {z : ℂ | f z = 0}) h
      simpa using hd
  have hSdisc : IsDiscrete S :=
    (hc.preimage Complex.continuous_ofReal.continuousOn Complex.ofReal_injective).mono
      (fun _ hx => hx.2)
  have hlarge (x : ℝ) : ∃ y ∈ S, x < y := by
    obtain ⟨z, hz, hroot⟩ := hunbounded x
    exact ⟨z, ⟨(le_max_left 0 x).trans_lt hz, hroot⟩, (le_max_right 0 x).trans_lt hz⟩
  have hSnonempty : S.Nonempty := by
    obtain ⟨z, hz, _⟩ := hlarge 0
    exact ⟨z, hz⟩
  letI : OrderBot S := {
    bot := ⟨sInf S, hSclosed.csInf_mem hSnonempty ⟨0, fun x hx => hx.1.le⟩⟩
    bot_le := fun x => csInf_le ⟨0, fun y hy => hy.1.le⟩ x.property }
  let : NoMaxOrder S := ⟨fun x => by
    obtain ⟨z, hz, h⟩ := hlarge x.val
    exact ⟨⟨z, hz⟩, h⟩⟩
  classical
  letI : LocallyFiniteOrder S := LocallyFiniteOrder.ofFiniteIcc (fun a b => by
    have hf : (S ∩ Icc a.val b.val).Finite :=
      (isCompact_Icc.inter_left hSclosed).finite (hSdisc.mono inter_subset_left)
    convert hf.preimage Subtype.val_injective.injOn using 1
    ext x
    simp)
  letI : SuccOrder S := LinearLocallyFiniteOrder.succOrder S
  letI : PredOrder S := LinearLocallyFiniteOrder.predOrder S
  let e := (orderIsoNatOfLinearSuccPredArch (ι := S)).symm
  refine ⟨fun n => (e n).val, fun m n h => e.strictMono h, fun n => (e n).property.1, ?_⟩
  intro x hx
  constructor
  · intro h
    obtain ⟨n, hn⟩ := e.surjective ⟨x, hx, h⟩
    exact ⟨n, (congrArg Subtype.val hn).symm⟩
  · rintro ⟨n, rfl⟩
    exact (e n).property.2

/-- Enumerate all actual positive zeros of the order-zero Bessel series. -/
theorem besselJ0_positive_zero_enumeration :
    ∃ ξ : ℕ → ℝ, StrictMono ξ ∧ (∀ j,0<ξ j) ∧
      (∀ x : ℝ,0<x → (besselJ₀ (x:ℂ)=0 ↔ ∃ j,x=ξ j)) :=
  positive_real_zero_enumeration besselJ₀ besselJ0_entire
    (by rw [besselJ0_zero_value]; exact one_ne_zero) besselJ0_positive_zeros_unbounded

end WP.V5.FoundationsClassical
