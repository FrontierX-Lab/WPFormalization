import Papers.WP.Proof.Analysis.ScaledSeriesConvolution
import Papers.WP.Proof.Analysis.BoundedComplexFamilyGluing
import Papers.WP.Proof.Analysis.BoundedFamilyPullback

/-! Finite convolution, actual analytic pullback, and finite-cover gluing
preserve a common one-factorial coefficient bound. All families retain their
literal values; overlap identities are proved before gluing. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma scaledSeriesConvolution_gevrey_one_bound (G:ℕ→ℂ→ℂ) (c:ℕ→ℝ) (t:ℂ→ℂ)
    (Cg Bg Cp Bp T:ℝ) (hCg:0≤Cg) (hBg:0≤Bg) (hCp:0≤Cp) (hBp:0≤Bp) (hT:0≤T)
    (z:ℂ) (hG:∀i,‖G i z‖≤Cg*Bg^i*(i.factorial:ℝ))
    (hc:∀i,|c i|≤Cp*Bp^i*(i.factorial:ℝ)) (ht:‖t z‖≤T) (j:ℕ) :
    ‖scaledSeriesConvolution G c t j z‖≤Cg*Cp*(2*max Bg (Bp*T))^j*(j.factorial:ℝ) := by
  let M:ℝ:=max Bg (Bp*T)
  have hM:0≤M:=hBg.trans (le_max_left _ _)
  have hterm(i:ℕ)(hi:i∈Finset.range (j+1)):
      ‖G i z*(c (j-i):ℂ)*t z^(j-i)‖≤Cg*Cp*M^j*(j.factorial:ℝ) := by
    have hij:i≤j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hsum:i+(j-i)=j:=Nat.add_sub_of_le hij
    have hfact:(i.factorial:ℝ)*((j-i).factorial:ℝ)≤(j.factorial:ℝ):=by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos j) (Nat.factorial_mul_factorial_dvd_factorial hij)
    have hpow:Bg^i*(Bp*T)^(j-i)≤M^j := by
      calc _ ≤ M^i*M^(j-i):=mul_le_mul (pow_le_pow_left₀ hBg (le_max_left _ _) _)
                (pow_le_pow_left₀ (mul_nonneg hBp hT) (le_max_right _ _) _) (by positivity) (by positivity)
           _ = _:=by rw[←pow_add,hsum]
    rw[norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    calc _ ≤ (Cg*Bg^i*(i.factorial:ℝ))*(Cp*Bp^(j-i)*((j-i).factorial:ℝ))*T^(j-i) := by
               exact mul_le_mul (mul_le_mul (hG i) (hc (j-i)) (abs_nonneg _) (by positivity))
                 (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity) (by positivity)
         _ = Cg*Cp*(Bg^i*(Bp*T)^(j-i))*((i.factorial:ℝ)*((j-i).factorial:ℝ)) := by
               rw[mul_pow]
               ring
         _ ≤ _:=mul_le_mul (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCg hCp)) hfact (by positivity) (by positivity)
  calc _ ≤ ∑i∈Finset.range (j+1),‖G i z*(c (j-i):ℂ)*t z^(j-i)‖:=norm_sum_le _ _
       _ ≤ ∑i∈Finset.range (j+1),Cg*Cp*M^j*(j.factorial:ℝ):=Finset.sum_le_sum hterm
       _ = (j+1:ℕ)*(Cg*Cp*M^j*(j.factorial:ℝ)):=by simp
       _ ≤ (2:ℝ)^j*(Cg*Cp*M^j*(j.factorial:ℝ)) := by
             apply mul_le_mul_of_nonneg_right _ (by positivity)
             exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=j))
       _ = _:=by dsimp only[M];rw[mul_pow];ring

lemma bounded_complex_family_gevrey_one_local_pullback (a b x : ℝ) (v : ℕ → ℝ → ℂ)
    (F : ℕ → ℂ → ℂ) (q : ℂ → ℂ) (R C B : ℝ) (hR : 0 < R)
    (hF : ∀ j, AnalyticOnNhd ℂ (F j) (Metric.ball 0 R))
    (hbound : ∀ j z, ‖z‖ < R → ‖F j z‖ ≤ C * B^j * (j.factorial : ℝ))
    (hq : AnalyticAt ℂ q (x : ℂ)) (hq0 : q (x : ℂ) = 0)
    (htrace : ∀ᶠ t : ℝ in 𝓝 x, t ∈ Icc a b → ∀ j, F j (q (t : ℂ)) = v j t) :
    ∃ r : ℝ, 0 < r ∧
      (∀ j, AnalyticOnNhd ℂ (fun z => F j (q z)) (Metric.ball (x : ℂ) r)) ∧
      (∀ j t, t ∈ Icc a b → (t : ℂ) ∈ Metric.ball (x : ℂ) r → F j (q (t : ℂ)) = v j t) ∧
      ∀ j z, z ∈ Metric.ball (x : ℂ) r → ‖F j (q z)‖ ≤ C * B^j * (j.factorial : ℝ) := by
  have hsmall : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), ‖q z‖ < R :=
    hq.continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by rw [hq0,norm_zero]; exact hR))
  obtain ⟨r1,hr1,hgood⟩ := Metric.eventually_nhds_iff.mp (hq.eventually_analyticAt.and hsmall)
  obtain ⟨r2,hr2,hreal⟩ := Metric.eventually_nhds_iff.mp htrace
  refine ⟨min r1 r2,lt_min hr1 hr2,?_,?_,?_⟩
  · intro j z hz
    have hdist : dist z (x : ℂ) < r1 := hz.trans_le (min_le_left _ _)
    have hstate := hgood hdist
    exact (hF j (q z) (by simpa only [Metric.mem_ball,dist_zero_right] using hstate.2)).comp hstate.1
  · intro j t ht hdist
    have hd : dist t x < min r1 r2 := by
      simpa only [Metric.mem_ball,complex_dist_ofReal_eq_real] using hdist
    exact hreal (hd.trans_le (min_le_right _ _)) ht j
  · intro j z hz
    exact hbound j (q z) (hgood (hz.trans_le (min_le_left _ _))).2

lemma exists_common_bounded_complex_family_gevrey_one_extension (a b : ℝ) (v : ℕ → ℝ → ℂ)
    (hlocal : ∀ x ∈ Icc a b, ∃ r C B : ℝ, 0 < r ∧ 0 < C ∧ 0 < B ∧
      ∃ f : ℕ → ℂ → ℂ,
        (∀ j, AnalyticOnNhd ℂ (f j) (Metric.ball (x : ℂ) r)) ∧
        (∀ j t, t ∈ Icc a b → (t : ℂ) ∈ Metric.ball (x : ℂ) r → f j (t : ℂ) = v j t) ∧
        ∀ j z, z ∈ Metric.ball (x : ℂ) r → ‖f j z‖ ≤ C * B^j * (j.factorial : ℝ)) :
    ∃ (Ω : Set ℂ) (F : ℕ → ℂ → ℂ) (C B : ℝ), IsOpen Ω ∧
      (∀ x ∈ Icc a b, (x : ℂ) ∈ Ω) ∧ 0 < C ∧ 0 < B ∧
      (∀ j, AnalyticOnNhd ℂ (F j) Ω) ∧
      (∀ j x, x ∈ Icc a b → F j (x : ℂ) = v j x) ∧
      ∀ j z, z ∈ Ω → ‖F j z‖ ≤ C * B^j * (j.factorial : ℝ) := by
  classical
  choose r C B hr hC hB f hfa hfr hfb using fun x : Icc a b => hlocal x x.property
  have hcompat (i k : Icc a b) (j : ℕ) : EqOn (f i j) (f k j)
      (Metric.ball ((i : ℝ) : ℂ) (r i) ∩ Metric.ball ((k : ℝ) : ℂ) (r k)) := by
    rcases lt_trichotomy (i : ℝ) (k : ℝ) with hik | hik | hki
    · exact complex_ball_overlap_identity_ordered a b i k (r i) (r k) i.property k.property hik
        (hr i) (hr k) (f i j) (f k j) (v j) (hfa i j) (hfa k j) (hfr i j) (hfr k j)
    · have he : i = k := Subtype.ext hik
      subst k
      exact fun z hz => rfl
    · have he := complex_ball_overlap_identity_ordered a b k i (r k) (r i) k.property i.property hki
        (hr k) (hr i) (f k j) (f i j) (v j) (hfa k j) (hfa i j) (hfr k j) (hfr i j)
      exact fun z hz => (he ⟨hz.2,hz.1⟩).symm
  let K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun i : Icc a b => Metric.ball ((i : ℝ) : ℂ) (r i))
    (fun i => Metric.isOpen_ball) (by
      rintro z ⟨x,hx,rfl⟩
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr ⟨x,hx⟩)⟩)
  let Ω : Set ℂ := ⋃ i ∈ t, Metric.ball ((i : ℝ) : ℂ) (r i)
  let F : ℕ → ℂ → ℂ := fun j z => if hz : z ∈ Ω then f (Classical.choose (mem_iUnion₂.mp hz)) j z else 0
  let C0 : ℝ := 1 + ∑ i ∈ t, C i
  let B0 : ℝ := 1 + ∑ i ∈ t, B i
  have hC0 : 0 < C0 := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i hi => (hC i).le))
  have hB0 : 0 < B0 := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i hi => (hB i).le))
  have hCle (i : Icc a b) (hi : i ∈ t) : C i ≤ C0 := by
    have he := Finset.single_le_sum (f := C) (fun k hk => (hC k).le) hi
    change C i ≤ 1 + ∑ k ∈ t, C k
    linarith only [he]
  have hBle (i : Icc a b) (hi : i ∈ t) : B i ≤ B0 := by
    have he := Finset.single_le_sum (f := B) (fun k hk => (hB k).le) hi
    change B i ≤ 1 + ∑ k ∈ t, B k
    linarith only [he]
  have hEq (i : Icc a b) (hi : i ∈ t) (j : ℕ) : EqOn (F j) (f i j) (Metric.ball ((i : ℝ) : ℂ) (r i)) := by
    intro z hz
    have hzΩ : z ∈ Ω := mem_iUnion₂.mpr ⟨i,hi,hz⟩
    dsimp only [F]
    rw [dite_eq_left hzΩ]
    exact hcompat _ i j ⟨(Classical.choose_spec (mem_iUnion₂.mp hzΩ)).2,hz⟩
  refine ⟨Ω,F,C0,B0,isOpen_iUnion (fun i => isOpen_iUnion (fun hi => Metric.isOpen_ball)),
    (fun x hx => ht ⟨x,hx,rfl⟩),hC0,hB0,?_,?_,?_⟩
  · intro j z hz
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    apply (hfa i j z hz).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact (hEq i hi j hw).symm
  · intro j x hx
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (ht ⟨x,hx,rfl⟩)
    exact (hEq i hi j hz).trans (hfr i j x hx hz)
  · intro j z hz
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    rw [hEq i hi j hz]
    exact (hfb i j z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (hCle i hi) (pow_le_pow_left₀ (hB i).le (hBle i hi) _) (pow_nonneg (hB i).le _) hC0.le) (Nat.cast_nonneg _))
end WP.Analysis.V5
