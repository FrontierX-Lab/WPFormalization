import Papers.WP.Proof.Analysis.V5Foundations.EntireOrder.ActualEntireOrderDefinitions
import Papers.WP.Proof.Analysis.HadamardFactorization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Genus-zero factorization at exact order one half.
Jensen's estimate counts actual analytic multiplicities. A finite Blaschke
decomposition identifies the convergent product, and reciprocal summability
gives uniform convergence on each closed disk. -/
noncomputable section
open Metric Complex Set Filter MeromorphicOn WP.Analysis Real
open scoped Topology
namespace WP.V5.Task2.Foundations

private lemma circle_bound_at_order_half (f : ℂ → ℂ) (horder : entireOrder f = 1/2) :
    ∀ᶠ R : ℝ in atTop, circleMaximum f R ≤ Real.exp (R ^ (3/4:ℝ)) := by
  let u (R : ℝ) := Real.log (Real.log (1+circleMaximum f R))/Real.log R
  have hlim : atTop.limsup u = (1/2:ℝ) := horder
  have hbounded : atTop.IsBoundedUnder (· ≤ ·) u := by
    by_contra hnot
    have hempty : {a : ℝ | ∀ᶠ y in map u atTop, y ≤ a} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      exact hnot ⟨a,ha⟩
    unfold Filter.limsup Filter.limsSup at hlim
    rw [hempty] at hlim
    norm_num at hlim
  have he : ∀ᶠ R in atTop, u R < (3/4:ℝ) :=
    eventually_lt_of_limsup_lt (by rw [hlim]; norm_num) hbounded
  filter_upwards [he, eventually_gt_atTop (1:ℝ)] with R hR hRone
  by_cases hM : 0 < circleMaximum f R
  · have hRp : 0 < R := lt_trans zero_lt_one hRone
    have hLog : 0 < Real.log (1+circleMaximum f R) := Real.log_pos (by linarith)
    have hSide := (div_lt_iff₀ (Real.log_pos hRone)).mp hR
    change Real.log (Real.log (1+circleMaximum f R)) < _ at hSide
    rw [← Real.log_rpow hRp] at hSide
    have hPow := (Real.log_lt_log_iff hLog (Real.rpow_pos_of_pos hRp _)).mp hSide
    have hExp := Real.exp_lt_exp.mpr hPow
    rw [Real.exp_log (by linarith : 0 < 1+circleMaximum f R)] at hExp
    linarith
  · exact (le_of_not_gt hM).trans (Real.exp_pos _).le

private lemma growth_at_order_half (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (horder : entireOrder f = 1/2) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (‖z‖ ^ (3/4:ℝ)) := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (circle_bound_at_order_half f horder)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0:ℂ) R₀).bddAbove_image hf.continuous.norm.continuousOn
  let B := max 1 A
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, hB, fun z => ?_⟩
  have hExp : 1 ≤ Real.exp (‖z‖ ^ (3/4:ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  by_cases hz : R₀ ≤ ‖z‖
  · have hCircle : ‖f z‖ ≤ circleMaximum f ‖z‖ := by
      apply le_csSup ((isCompact_sphere (0:ℂ) ‖z‖).bddAbove_image hf.continuous.norm.continuousOn)
      exact ⟨z, mem_sphere_zero_iff_norm.mpr rfl, rfl⟩
    exact (hCircle.trans (hR₀ _ hz)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hB)
  · have hZA : ‖f z‖ ≤ A := hA ⟨z, mem_closedBall_zero_iff.mpr (le_of_not_ge hz), rfl⟩
    exact hZA.trans ((le_max_right _ _).trans (le_mul_of_one_le_right
      (zero_le_one.trans hB) hExp))

private lemma analytic_order_ne_top_entire (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hzero : f 0 ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  intro htop
  have he := (analyticOrderAt_eq_top.mp htop)
  have hglob : f = (fun _ : ℂ => (0 : ℂ)) :=
    AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z)
      (fun _ _ => analyticAt_const) he
  exact hzero (congrFun hglob 0)

private lemma roots_exhaust (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hzero : f 0 ≠ 0)
    (roots : ℕ → ℂ)
    (hroots : ∀ z : ℂ, {j | roots j = z}.Finite ∧
      {j | roots j = z}.ncard = analyticOrderNatAt f z) :
    ∀ z : ℂ, f z = 0 ↔ ∃ j, z = roots j := by
  intro z
  have hfZ := hf.analyticAt z
  have horder := analytic_order_ne_top_entire f hf hzero z
  have hn : (analyticOrderNatAt f z : ℕ∞) = analyticOrderAt f z := ENat.natCast_toNat horder
  have hequiv : analyticOrderNatAt f z = 0 ↔ f z ≠ 0 := by
    rw [← hfZ.analyticOrderAt_eq_zero, ← hn]
    exact_mod_cast (Iff.rfl : analyticOrderNatAt f z = 0 ↔ analyticOrderNatAt f z = 0)
  constructor
  · intro hz
    have hh : {j | roots j = z}.ncard ≠ 0 := fun he => (hequiv.mp ((hroots z).2.symm.trans he)) hz
    have hncard := (Set.ncard_pos (hroots z).1).mp (Nat.pos_of_ne_zero hh)
    obtain ⟨n, hn⟩ := hncard
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    by_contra hfz
    have hh : 0 < {j | roots j = roots n}.ncard :=
      (Set.ncard_pos (hroots (roots n)).1).mpr ⟨n, rfl⟩
    rw [(hroots (roots n)).2, hequiv.mpr hfz] at hh
    omega


private lemma divisor_at_root_count (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (roots : ℕ → ℂ) (hroots : ∀ z : ℂ, {j | roots j = z}.Finite ∧
      {j | roots j = z}.ncard = analyticOrderNatAt f z)
    {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    divisor f U z = ({j | roots j = z}.ncard : ℤ) := by
  have han : AnalyticOnNhd ℂ f U := fun z _ => hf.analyticAt z
  have ho := ENat.natCast_toNat (analytic_order_ne_top_entire f hf hf0 z)
  have ho' : (analyticOrderNatAt f z : ℕ∞) = analyticOrderAt f z := ho
  rw [han.divisor_apply hz, (hroots z).2, ← ho']
  rfl

private theorem roots_card_le_jensen (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hzero : f 0 ≠ 0)
    (roots : ℕ → ℂ) (hroots : ∀ z : ℂ, {j | roots j = z}.Finite ∧
      {j | roots j = z}.ncard = analyticOrderNatAt f z)
    (r M : ℝ) (hr : 0 < r) (hM : 1 ≤ M)
    (hbound : ∀ z ∈ sphere (0 : ℂ) (2*r), ‖f z‖ ≤ M)
    (s : Finset ℕ) (hs : ∀ n ∈ s, ‖roots n‖ ≤ r) :
    (s.card : ℝ) ≤ Real.log (M / ‖f 0‖) / Real.log 2 := by
  classical
  have han (R : ℝ) : AnalyticOnNhd ℂ f (closedBall 0 R) := fun z _ => hf.analyticAt z
  let D := divisor f (closedBall 0 r)
  have hfin : Function.HasFiniteSupport D := D.finiteSupport (isCompact_closedBall 0 r)
  have hcount_le (z : ℂ) (hz : z ∈ s.image roots) :
      ((s.filter (fun i => roots i = z)).card : ℤ) ≤ D z := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hdiv := divisor_at_root_count f hf hzero roots hroots (mem_closedBall_zero_iff.mpr (hs i hi))
    change D (roots i) = _ at hdiv
    rw [hdiv]
    exact_mod_cast Set.ncard_le_ncard (t := {j | roots j = roots i})
      (s := ((s.filter (fun j => roots j = roots i)):Set ℕ))
      (fun j hj => (Finset.mem_filter.mp hj).2) (hroots (roots i)).1
  have hsub : s.image roots ⊆ hfin.toFinset := by
    intro z hz
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hz
    have hc : 0 < (s.filter (fun j => roots j = z)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
    apply hfin.mem_toFinset.mpr
    change D z ≠ 0
    exact ((by exact_mod_cast hc : (0:ℤ) < ((s.filter fun j => roots j = z).card:ℤ)).trans_le
      (hcount_le z hz)).ne'
  have hcount : (s.card : ℤ) ≤ ∑ᶠ z, D z := by
    calc
      (s.card : ℤ) = ∑ z ∈ s.image roots, ((s.filter (fun i => roots i = z)).card : ℤ) := by
        exact_mod_cast Finset.card_eq_sum_card_image roots s
      _ ≤ ∑ z ∈ s.image roots, D z := Finset.sum_le_sum hcount_le
      _ ≤ ∑ᶠ z, D z := by
        rw [finsum_eq_sum D hfin]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (han r).divisor_nonneg z)
  have hj := (han |2*r|).sum_divisor_le (r := r) (R := 2*r)
    (by simpa [abs_of_pos hr]) (by rw [abs_of_pos hr, abs_of_pos (by positivity)]; linarith)
    hM hzero (by simpa [abs_of_pos (by positivity : 0 < 2*r)] using hbound)
  have hc : (s.card : ℝ) ≤ ((∑ᶠ z, D z : ℤ) : ℝ) := by exact_mod_cast hcount
  have hratio : 2*r/r = 2 := by field_simp
  change ((∑ᶠ z, divisor f (closedBall 0 |r|) z : ℤ) : ℝ) ≤ _ at hj
  rw [abs_of_pos hr, hratio] at hj
  exact hc.trans hj

private theorem power_growth_roots_count (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hzero : f 0 ≠ 0)
    (A : ℝ) (hA : 1 ≤ A) (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ A*Real.exp (‖z‖ ^ (3/4:ℝ)))
    (roots : ℕ → ℂ) (hroots : ∀ z : ℂ, {j | roots j = z}.Finite ∧
      {j | roots j = z}.ncard = analyticOrderNatAt f z) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℕ, ∀ r : ℝ, 1 ≤ r →
      (∀ n ∈ s, ‖roots n‖ ≤ r) → (s.card : ℝ) ≤ C * r^(3/4:ℝ) := by
  let D := |Real.log A-Real.log ‖f 0‖|
  let C := (D + (2:ℝ)^(3/4:ℝ)) / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, div_pos (by dsimp [D]; positivity) hlog, ?_⟩
  intro s r hr hs
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hp : 1 ≤ r^(3/4:ℝ) := Real.one_le_rpow hr (by norm_num)
  let M := A*Real.exp ((2*r)^(3/4:ℝ))
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by positivity))
  have hbound : ∀ z ∈ sphere (0:ℂ) (2*r), ‖f z‖ ≤ M := by
    intro z hz
    have hn := mem_sphere_zero_iff_norm.mp hz
    simpa [M, hn] using hgrowth z
  have hc := roots_card_le_jensen f hf hzero roots hroots r M hrpos hM hbound s hs
  apply hc.trans
  have hnorm := norm_pos_iff.mpr hzero
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hlogM : Real.log (M/‖f 0‖) =
      Real.log A - Real.log ‖f 0‖ + (2:ℝ)^(3/4:ℝ) * r^(3/4:ℝ) := by
    rw [Real.log_div (by positivity : M ≠ 0) hnorm.ne']
    dsimp [M]
    rw [Real.log_mul hApos.ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hrpos.le]
    ring
  rw [hlogM]
  dsimp [C]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hlog.le
  have hsmall : Real.log A - Real.log ‖f 0‖ ≤ D := le_abs_self _
  have hbig : D ≤ D * r^(3/4:ℝ) := le_mul_of_one_le_right (abs_nonneg _) hp
  linarith


/-- A uniform finite-subset counting bound makes every bounded ball finite. -/
private theorem finite_roots_in_ball_of_power_count (roots : ℕ → ℂ) (C : ℝ)
    (hcount : ∀ s : Finset ℕ, ∀ R : ℝ, 1 ≤ R →
      (∀ n ∈ s, ‖roots n‖ ≤ R) → (s.card : ℝ) ≤ C * R^(3/4:ℝ))
    (R : ℝ) (hR : 1 ≤ R) : {n : ℕ | ‖roots n‖ ≤ R}.Finite := by
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (C * R^(3/4:ℝ))
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have h := hcount s R hR (fun n hn => hs hn)
  rw [hcard] at h
  exact (not_le_of_gt hN) h

/-- Counting at exponent three quarters implies summability of reciprocal root norms.
The counting hypothesis includes the finitely many small roots, and annuli
with successive radii in ratio sixteen yield a geometric bound on the tail. -/
private theorem summable_inv_norm_of_power_count (roots : ℕ → ℂ) (C : ℝ) (hC : 0 < C)
    (hcount : ∀ s : Finset ℕ, ∀ R : ℝ, 1 ≤ R →
      (∀ n ∈ s, ‖roots n‖ ≤ R) → (s.card : ℝ) ≤ C * R^(3/4:ℝ)) :
    Summable (fun n : ℕ => ‖roots n‖⁻¹) := by
  classical
  let level (n : ℕ) : ℕ :=
    if h : 1 ≤ ‖roots n‖ then
      (Classical.choose (exists_nat_pow_near h (by norm_num : (1 : ℝ) < 16))) + 1
    else 0
  let s (k : ℕ) : Set ℕ := {n | level n = k}
  have hpartition : ∀ n : ℕ, ∃! k : ℕ, n ∈ s k := by
    intro n
    exact ⟨level n, rfl, fun k hk => hk.symm⟩
  have hlevel (n k : ℕ) (hn : n ∈ s (k + 1)) :
      (16 : ℝ) ^ k ≤ ‖roots n‖ ∧ ‖roots n‖ < 16 ^ (k + 1) := by
    change level n = k + 1 at hn
    dsimp [level] at hn
    split_ifs at hn with h
    · have heq := Nat.add_right_cancel hn
      simpa only [heq] using Classical.choose_spec
        (exists_nat_pow_near h (by norm_num : (1 : ℝ) < 16))
  have hsmall : (s 0).Finite := by
    apply (finite_roots_in_ball_of_power_count roots C hcount 1 le_rfl).subset
    intro n hn
    change ‖roots n‖ ≤ 1
    change level n = 0 at hn
    by_contra h
    have hnorm : 1 ≤ ‖roots n‖ := le_of_lt (not_le.mp h)
    simp [level, hnorm] at hn
  have hsum (k : ℕ) (u : Finset (s (k + 1))) :
      ∑ n ∈ u, ‖roots n‖⁻¹ ≤ 8 * C * (1 / 2 : ℝ) ^ k := by
    let emb : s (k + 1) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : (u.card : ℝ) ≤ C * (((16 : ℝ) ^ (k + 1))^(3/4:ℝ)) := by
      have hc := hcount (u.map emb) ((16 : ℝ) ^ (k + 1))
        (one_le_pow₀ (by norm_num)) (by
          intro n hn
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hn
          exact (hlevel a k a.property).2.le)
      simpa only [Finset.card_map] using hc
    have h16 : (16:ℝ)^(3/4:ℝ) = 8 := by
      rw [show (16:ℝ) = (2:ℝ)^4 by norm_num, ← Real.rpow_natCast_mul (by norm_num) 4,
        show ((4:ℕ):ℝ)*(3/4) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hp : ((16:ℝ)^(k+1))^(3/4:ℝ) = (8:ℝ)^(k+1) := by
      rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num), h16]
    rw [hp] at hcard
    calc
      _ ≤ ∑ _n ∈ u, ((16 : ℝ) ^ k)⁻¹ := by
        apply Finset.sum_le_sum
        intro n _
        exact inv_anti₀ (by positivity) (hlevel n k n.property).1
      _ = (u.card : ℝ) / (16 : ℝ) ^ k := by simp [div_eq_mul_inv]
      _ ≤ (C * (8 : ℝ) ^ (k + 1)) / (16 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hcard (by positivity)
      _ = 8 * C * (1 / 2 : ℝ) ^ k := by
        rw [show (16 : ℝ) = 8 * 2 by norm_num, mul_pow, pow_succ, div_pow]
        field_simp
        ring
  have hnonneg : 0 ≤ (fun n : ℕ => ‖roots n‖⁻¹) := fun n => by positivity
  apply (summable_partition hnonneg hpartition).2
  constructor
  · intro k
    cases k with
    | zero =>
        let := hsmall.fintype
        exact summable_of_hasFiniteSupport (Set.toFinite _)
    | succ k =>
        exact summable_of_sum_le (fun n => by positivity) (hsum k)
  · apply (summable_nat_add_iff 1).mp
    have hgeom := (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left (8 * C)
    apply Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun n => by positivity)) _ hgeom
    intro k
    exact Real.tsum_le_of_sum_le (fun n => by positivity) (hsum k)


/-- Identifies Mathlib's canonical divisor with the finite multiset of indexed roots. -/
private theorem finite_canonical_product_of_multiplicities
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (roots : ℕ → ℂ) (hroots : ∀ z : ℂ, {j | roots j = z}.Finite ∧
      {j | roots j = z}.ncard = analyticOrderNatAt f z)
    (R : ℝ) (s : Finset ℕ) (hs : ∀ n, n ∈ s ↔ ‖roots n‖ < R) (z : ℂ) :
    (∏ᶠ a, (canonicalFactor R a z) ^ (divisor f (ball 0 R) a)) =
      ∏ n ∈ s, canonicalFactor R (roots n) z := by
  classical
  have hEx := roots_exhaust f hf hf0 roots hroots
  have hsub : Function.mulSupport (fun a => (canonicalFactor R a z) ^ (divisor f (ball 0 R) a)) ⊆
      (s.image roots : Set ℂ) := by
    intro a ha
    have hD : divisor f (ball 0 R) a ≠ 0 := fun hh => ha (by simp [hh])
    have hball : a ∈ ball 0 R := (divisor f (ball 0 R)).supportWithinDomain hD
    have hfa : f a = 0 := by
      by_contra hnz
      have hdiv := divisor_at_root_count f hf hf0 roots hroots hball
      obtain ⟨hfin, hcard⟩ := hroots a
      have hEmpty : {j | roots j = a} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        exact hnz ((hEx a).mpr ⟨j, hj.symm⟩)
      rw [hEmpty, Set.ncard_empty, Nat.cast_zero] at hdiv
      exact hD hdiv
    obtain ⟨n, rfl⟩ := (hEx a).mp hfa
    exact Finset.mem_image.mpr ⟨n, (hs n).mpr (mem_ball_zero_iff.mp hball), rfl⟩
  have hcount (a : ℂ) (ha : a ∈ s.image roots) :
      divisor f (ball 0 R) a = ((s.filter (fun i => roots i = a)).card : ℤ) := by
    obtain ⟨j, hj, hja⟩ := Finset.mem_image.mp ha
    have haball : ‖a‖ < R := hja ▸ (hs j).mp hj
    have he : (s.filter (fun i => roots i = a)) = (hroots a).1.toFinset := by
      ext i
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hs]
      constructor
      · exact And.right
      · intro hi
        exact ⟨hi.symm ▸ haball, hi⟩
    rw [divisor_at_root_count f hf hf0 roots hroots (mem_ball_zero_iff.mpr haball),
      ncard_eq_toFinset_card _ (hroots a).1, he]
  calc
    _ = ∏ a ∈ s.image roots, (canonicalFactor R a z) ^ (divisor f (ball 0 R) a) :=
      finprod_eq_prod_of_mulSupport_subset _ hsub
    _ = ∏ a ∈ s.image roots, (canonicalFactor R a z)^((s.filter (fun i => roots i = a)).card) := by
      apply Finset.prod_congr rfl
      intro a ha
      rw [hcount a ha, zpow_natCast]
    _ = _ := by
      have h := Finset.prod_fiberwise_of_maps_to' (s := s) (t := s.image roots)
        (fun i hi => Finset.mem_image_of_mem roots hi) (fun a => canonicalFactor R a z)
      simpa only [Finset.prod_const] using h

/-- The finite canonical decomposition, evaluated away from zeros, has exactly
the enumerated root product with multiplicity. -/
private theorem ecanonicalDecomp_eval_roots_with_multiplicity
    (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (roots : ℕ → ℂ)
    (hroots : ∀ z : ℂ, {j | roots j = z}.Finite ∧
      {j | roots j = z}.ncard = analyticOrderNatAt f z)
    (R : ℝ) (hR : 0 < R) (hboundary : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0)
    (s : Finset ℕ) (hs : ∀ n, n ∈ s ↔ ‖roots n‖ < R)
    (D : ECanonicalDecomp f g R) (z : ℂ) (hz : z ∈ closedBall 0 R) (hfz : f z ≠ 0) :
    g z = (∏ n ∈ s, canonicalFactor R (roots n) z) * f z := by
  have horder : meromorphicOrderAt f z = 0 :=
    (hf.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfz
  have he := D.eq_smul_meromorphicTrailingCoeffAt_of_meromorphicOrderAt hz horder hR
  have hboundaryDiv : divisor f (sphere (0 : ℂ) R) = 0 := by
    ext w
    by_cases hw : w ∈ sphere (0 : ℂ) R
    · have ho : meromorphicOrderAt f w = 0 :=
        (hf.analyticAt w).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hboundary w hw)
      rw [divisor_apply (fun w _ => (hf.analyticAt w).meromorphicAt) hw, ho]
      simp
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hw]
  simpa only [hboundaryDiv, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
    neg_zero, zpow_zero, finprod_one, mul_one, smul_eq_mul,
    (hf.analyticAt z).meromorphicTrailingCoeffAt_of_ne_zero hfz,
    finite_canonical_product_of_multiplicities f hf hf0 roots hroots R s hs z] using he

/-- A normalized finite Blaschke factor times the finite genus-zero product
is the original normalized function times the finite-radius correction. -/
private theorem finite_blaschke_normalized_identity_with_multiplicity
    (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (roots : ℕ → ℂ)
    (hroots : ∀ z : ℂ, {j | roots j = z}.Finite ∧
      {j | roots j = z}.ncard = analyticOrderNatAt f z)
    (R : ℝ) (hR : 0 < R) (hboundary : ∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0)
    (s : Finset ℕ) (hs : ∀ n, n ∈ s ↔ ‖roots n‖ < R)
    (D : ECanonicalDecomp f g R) (z : ℂ) (hz : z ∈ ball 0 R) (hfz : f z ≠ 0) :
    (g z / g 0) * (∏ n ∈ s, (1 - z / roots n)) =
      (f z / f 0) * (∏ n ∈ s, (1 - (starRingEnd ℂ) (roots n) * z / (R : ℂ) ^ 2)) := by
  have hEx := roots_exhaust f hf hf0 roots hroots
  have hrootne (n : ℕ) : roots n ≠ 0 := by
    intro h
    exact hf0 (h ▸ (hEx (roots n)).mpr ⟨n, rfl⟩)
  have hzne (n : ℕ) : z ≠ roots n := fun h => hfz ((hEx z).mpr ⟨n, h⟩)
  have hz0 : (0 : ℂ) ∈ closedBall (0 : ℂ) R := by simpa using hR.le
  have hez := ecanonicalDecomp_eval_roots_with_multiplicity f g hf hf0 roots hroots
    R hR hboundary s hs D z (ball_subset_closedBall hz) hfz
  have he0 := ecanonicalDecomp_eval_roots_with_multiplicity f g hf hf0 roots hroots
    R hR hboundary s hs D 0 hz0 hf0
  have hp : (∏ n ∈ s, canonicalFactor R (roots n) z) *
      (∏ n ∈ s, (1 - z / roots n)) =
      (∏ n ∈ s, canonicalFactor R (roots n) 0) *
      (∏ n ∈ s, (1 - (starRingEnd ℂ) (roots n) * z / (R : ℂ) ^ 2)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun n _ => canonicalFactor_mul_linear R hR (roots n) z
      (hrootne n) (hzne n))
  have hg0 : g 0 ≠ 0 := D.ne_zero 0 hz0
  field_simp
  rw [hez, he0]
  simp only [mul_comm z]
  linear_combination (f z * f 0) * hp


private lemma sublinear_ratio_eq (R : ℝ) (hR : 0 < R) :
    R^(3/4:ℝ)/R = R^(-(1/4):ℝ) := by
  simpa only [Real.rpow_one, show (3/4:ℝ)-1=-(1/4) by norm_num] using
    (Real.rpow_sub hR (3/4) 1).symm

private theorem blaschke_correction_of_power_count
    (roots : ℕ → ℂ) (s : ℕ → Finset ℕ) (R : ℕ → ℝ) (C : ℝ) (z : ℂ)
    (hR : ∀ k, 0 < R k) (hRtop : Tendsto R atTop atTop)
    (hs : ∀ k n, n ∈ s k → ‖roots n‖ ≤ R k)
    (hc : ∀ k, ((s k).card : ℝ) ≤ C * (R k)^(3/4:ℝ)) :
    Tendsto (fun k => ∏ n ∈ s k,
      (1 - (starRingEnd ℂ) (roots n) * z / (R k : ℂ) ^ 2)) atTop (𝓝 1) := by
  let δ (k n : ℕ) : ℂ := -((starRingEnd ℂ) (roots n)*z/(R k:ℂ)^2)
  have hsum (k : ℕ) : (∑ n ∈ s k, ‖δ k n‖) ≤ C * ‖z‖ * (R k)^(-(1/4):ℝ) := by
    have hRk := hR k
    have hnorm (n : ℕ) : ‖δ k n‖ = ‖roots n‖ * ‖z‖ / (R k)^2 := by
      simp [δ, norm_pow, Complex.norm_real, abs_of_pos (hR k)]
    calc
      _ ≤ ∑ _n ∈ s k, R k * ‖z‖/(R k)^2 := by
        apply Finset.sum_le_sum
        intro n hn
        rw [hnorm]
        gcongr
        exact hs k n hn
      _ = (s k).card * (R k * ‖z‖/(R k)^2) := by simp
      _ ≤ (C * (R k)^(3/4:ℝ))*(R k * ‖z‖/(R k)^2) :=
        mul_le_mul_of_nonneg_right (hc k) (by positivity)
      _ = _ := by
        rw [← sublinear_ratio_eq _ (hR k)]
        field_simp
  have hlim : Tendsto (fun k => C * ‖z‖ * (R k)^(-(1/4):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4:ℝ))).comp hRtop).const_mul (C*‖z‖)
  have hexp : Tendsto (fun k => Real.exp (C * ‖z‖ * (R k)^(-(1/4):ℝ)) - 1)
      atTop (𝓝 0) := by simpa using (Real.continuous_exp.tendsto 0 |>.comp hlim).sub_const 1
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hexp
  calc
    _ = ‖(∏ n ∈ s k, (1 + δ k n)) - 1‖ := rfl
    _ ≤ Real.exp (∑ n ∈ s k, ‖δ k n‖) - 1 := (s k).norm_prod_one_add_sub_one_le _
    _ ≤ _ := by gcongr; exact hsum k

private theorem power_growth_exists_blaschke_log
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (A : ℝ) (hA : 1 ≤ A) (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ A*Real.exp (‖z‖^(3/4:ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0) →
      ∃ g h : ℂ → ℂ, ECanonicalDecomp f g R ∧
        DifferentiableOn ℂ h (ball 0 R) ∧ h 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) R, Complex.exp (h z) = g z / g 0) ∧
        ∀ z ∈ ball (0 : ℂ) R,
          ‖h z‖ ≤ 2 * (C * R^(3/4:ℝ)) * ‖z‖ / (R - ‖z‖) := by
  let C := |Real.log A - Real.log ‖f 0‖| + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  refine ⟨C, hC, ?_⟩
  intro R hR hboundary
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hApos : 0 < A := zero_lt_one.trans_le hA
  let M := A * Real.exp (R^(3/4:ℝ))
  obtain ⟨g, hdec, hg, hg0⟩ := exists_ecanonicalDecomp_norm_bounds f hf hf0 R M hRpos
    hboundary (fun z hz => by simpa only [mem_sphere_zero_iff_norm.mp hz] using hgrowth z)
  have hlogbound : ∀ z ∈ ball (0 : ℂ) R,
      Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ C * R^(3/4:ℝ) := by
    intro z hz
    have hgz : 0 < ‖g z‖ := norm_pos_iff.mpr (hdec.ne_zero z (ball_subset_closedBall hz))
    have hgf : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0
    have hlz := Real.log_le_log hgz (hg z (ball_subset_closedBall hz))
    have hl0 := Real.log_le_log hgf hg0
    have hlogM : Real.log M = Real.log A + R^(3/4:ℝ) := by
      dsimp [M]
      rw [Real.log_mul hApos.ne' (Real.exp_ne_zero _), Real.log_exp]
    have hp : 1 ≤ R^(3/4:ℝ) := Real.one_le_rpow hR (by norm_num)
    have hab := le_abs_self (Real.log A - Real.log ‖f 0‖)
    have hmul := le_mul_of_one_le_right (abs_nonneg (Real.log A - Real.log ‖f 0‖)) hp
    dsimp [C]
    rw [hlogM] at hlz
    nlinarith
  obtain ⟨h, hdiff, hzero, hexp, hbound⟩ := exists_normalized_analytic_log_ball_bound g R
    (C * R^(3/4:ℝ)) hRpos (mul_pos hC (Real.rpow_pos_of_pos hRpos _))
    (hdec.analyticOnNhd.differentiableOn.mono ball_subset_closedBall)
    (fun z hz => hdec.ne_zero z (ball_subset_closedBall hz)) hlogbound
  exact ⟨g, h, hdec, hdiff, hzero, hexp, hbound⟩

set_option maxHeartbeats 1200000 in
/-- The genus-zero product at exact order one half, including root multiplicities. -/
theorem hadamard_order_half_proved (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h0 : f 0 ≠ 0) (horder : entireOrder f = 1/2) (roots : ℕ → ℂ)
    (hroots : ∀ z : ℂ, {j | roots j = z}.Finite ∧
      {j | roots j = z}.ncard = analyticOrderNatAt f z) :
    (∀ z : ℂ, HasProd (fun j => 1-z/roots j) (f z/f 0)) ∧
    (∀ R : ℝ, 0 ≤ R → TendstoUniformlyOn
      (fun n : ℕ => fun z : ℂ => f 0 * ∏ j ∈ Finset.range n, (1-z/roots j))
      f atTop (Metric.closedBall 0 R)) := by
  classical
  have hEx := roots_exhaust f hf h0 roots hroots
  have hroot (n : ℕ) : f (roots n) = 0 := (hEx _).mpr ⟨n, rfl⟩
  have hne (n : ℕ) : roots n ≠ 0 := by
    intro h
    exact h0 (h ▸ hroot n)
  obtain ⟨A, hA, hgrowth⟩ := growth_at_order_half f hf horder
  obtain ⟨C, hC, hcount⟩ := power_growth_roots_count f hf h0 A hA hgrowth roots hroots
  have hsum := summable_inv_norm_of_power_count roots C hC hcount
  obtain ⟨L, hL, hlogs⟩ := power_growth_exists_blaschke_log f hf h0 A hA hgrowth
  choose R hRlo hRhi hRavoid using fun k : ℕ => exists_root_free_radius roots ((k : ℝ) + 1)
  have hRone (k : ℕ) : 1 ≤ R k := by linarith [Nat.cast_nonneg (α := ℝ) k, hRlo k]
  have hRpos (k : ℕ) : 0 < R k := zero_lt_one.trans_le (hRone k)
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) (fun k => by linarith [hRlo k])
    exact tendsto_natCast_atTop_atTop
  have hboundary (k : ℕ) : ∀ z ∈ sphere (0 : ℂ) (R k), f z ≠ 0 := by
    intro z hz hfz
    obtain ⟨n, rfl⟩ := (hEx z).mp hfz
    exact hRavoid k n (mem_sphere_zero_iff_norm.mp hz)
  have hfinite (k : ℕ) : {n : ℕ | ‖roots n‖ < R k}.Finite := by
    apply (finite_roots_in_ball_of_power_count roots C hcount (R k) (hRone k)).subset
    intro n hn
    change ‖roots n‖ ≤ R k
    exact le_of_lt hn
  let s (k : ℕ) : Finset ℕ := (hfinite k).toFinset
  have hs (k n : ℕ) : n ∈ s k ↔ ‖roots n‖ < R k := by simp [s]
  have hsbound (k n : ℕ) (hn : n ∈ s k) : ‖roots n‖ ≤ R k := ((hs k n).mp hn).le
  have hscount (k : ℕ) : ((s k).card : ℝ) ≤ C * (R k)^(3/4:ℝ) :=
    hcount (s k) (R k) (hRone k) (hsbound k)
  have hstop : Tendsto s atTop atTop := by
    rw [atTop_finset_eq_iInf, tendsto_iInf]
    intro n
    rw [tendsto_principal]
    filter_upwards [hRtop.eventually (eventually_gt_atTop ‖roots n‖)] with k hk
    exact Finset.singleton_subset_iff.mpr ((hs k n).mpr hk)
  choose g h hdec hdiff hhzero hexp hbound using
    fun k => hlogs (R k) (hRone k) (hboundary k)
  have hIdent (z : ℂ) : genusZeroProduct roots z = f z/f 0 := by
    have hprod := genusZeroProduct_hasProd roots hsum z
    by_cases hfz : f z = 0
    · rw [(genusZeroProduct_eq_zero_iff roots hne hsum z).mpr ((hEx z).mp hfz), hfz, zero_div]
    have hP : Tendsto (fun k => ∏ n ∈ s k, (1 - z / roots n)) atTop
        (𝓝 (genusZeroProduct roots z)) := hprod.comp hstop
    have hQ := blaschke_correction_of_power_count roots s R C z hRpos hRtop hsbound hscount
    have hlogzero : Tendsto (fun k => h k z) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hb : ∀ᶠ k in atTop, ‖h k z‖ ≤ 4*L*‖z‖ * (R k)^(-(1/4):ℝ) := by
        filter_upwards [hRtop.eventually (eventually_gt_atTop (2*‖z‖+1))] with k hk
        have hz : z ∈ ball (0:ℂ) (R k) := mem_ball_zero_iff.mpr (by linarith [norm_nonneg z])
        have hRk := hRpos k
        calc
          _ ≤ 2*(L*(R k)^(3/4:ℝ))*‖z‖/(R k - ‖z‖) := hbound k z hz
          _ ≤ 2*(L*(R k)^(3/4:ℝ))*‖z‖/(R k/2) :=
            div_le_div_of_nonneg_left (by positivity) (half_pos (hRpos k)) (by linarith)
          _ = _ := by
            rw [← sublinear_ratio_eq _ (hRpos k)]
            ring
      have hlim : Tendsto (fun k => 4*L*‖z‖ * (R k)^(-(1/4):ℝ)) atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def] using
          ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4:ℝ))).comp hRtop).const_mul (4*L*‖z‖)
      exact squeeze_zero' (Filter.Eventually.of_forall (fun k => norm_nonneg (h k z))) hb hlim
    have hE : Tendsto (fun k => Complex.exp (h k z)) atTop (𝓝 1) := by
      simpa only [Complex.exp_zero, Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp hlogzero
    have hid : (fun k => Complex.exp (h k z) * (∏ n ∈ s k, (1 - z / roots n))) =ᶠ[atTop]
        (fun k => (f z / f 0) *
          (∏ n ∈ s k, (1 - (starRingEnd ℂ) (roots n) * z / (R k : ℂ) ^ 2))) := by
      filter_upwards [hRtop.eventually (eventually_gt_atTop ‖z‖)] with k hk
      have hz : z ∈ ball (0 : ℂ) (R k) := mem_ball_zero_iff.mpr hk
      rw [hexp k z hz]
      exact finite_blaschke_normalized_identity_with_multiplicity f (g k) hf h0 roots hroots
        (R k) (hRpos k) (hboundary k) (s k) (hs k) (hdec k) z hz hfz
    have heq := tendsto_nhds_unique ((hE.mul hP).congr' hid) (hQ.const_mul (f z / f 0))
    simpa only [one_mul, mul_one] using heq
  refine ⟨fun z => hIdent z ▸ genusZeroProduct_hasProd roots hsum z, ?_⟩
  intro r _
  have hUniform := (genusZeroProduct_hasProdUniformlyOn roots hsum (closedBall 0 r)
    (isCompact_closedBall 0 r)).tendstoUniformlyOn_finsetRange
  have hScale : UniformContinuous (fun z : ℂ => f 0 * z) :=
    ((ContinuousLinearMap.lsmul ℂ ℂ) (f 0)).uniformContinuous
  apply (hScale.comp_tendstoUniformlyOn hUniform).congr_right
  intro z _
  change f 0 * genusZeroProduct roots z = f z
  rw [hIdent, mul_comm, div_mul_cancel₀ _ h0]

end WP.V5.Task2.Foundations
