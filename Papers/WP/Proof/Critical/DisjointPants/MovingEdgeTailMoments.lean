import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCampbellNormalization

/-! Mixed upper-tail moments of the genuinely disjoint physical pants
tuples at the original moving scale, before geometric isolation. -/
noncomputable section
set_option autoImplicit false

namespace WP.V5.Critical.DisjointPants
open WP WP.External WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeScalarProof
open WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory Asymptotics
open scoped _root_.Topology BigOperators ENNReal

universe u v w z

/-- The closed deficit superlevel is exactly the original physical interval,
including the upper waist endpoint. -/
theorem moving_edge_model_superlevel_Icc (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (ht : a*c^2 < 1/4) :
    {s : ℝ | 0 ≤ s ∧ a ≤ waistProfile s/c^2} = Icc 0 (edgeWaistCutoff a c) := by
  obtain ⟨hS,hS₁⟩ := actual_waist_threshold_exact a c ha hc ht
  ext s
  constructor
  · rintro ⟨hs,hge⟩
    refine ⟨hs,?_⟩
    by_contra! hh
    have hlt := waistProfile_strictAntiOn hS.le hs hh
    have hl := (le_div_iff₀ (sq_pos_of_pos hc)).mp hge
    rw [hS₁] at hlt
    exact (not_lt_of_ge hl) hlt
  · intro hs
    refine ⟨hs.1,(le_div_iff₀ (sq_pos_of_pos hc)).mpr ?_⟩
    rw [←hS₁]
    exact waistProfile_strictAntiOn.antitoneOn hs.1 hS.le hs.2

theorem moving_edge_cutoff_sublog (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝[>] (0:ℝ)))
    (hlog : (fun g : ℕ => Real.log (1/c g)) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a : ℝ) (ha : 0 < a) :
    (fun g => edgeWaistCutoff a (c g)) =o[atTop] (fun g => Real.log (g:ℝ)) := by
  have hBase : Tendsto (fun g : ℕ => Real.log (g:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hErr := (actual_waist_cutoff_log_asymptotic a ha).comp hc
  have hErr₀ := hErr.mul (tendsto_inv_atTop_zero.comp hBase)
  have hMain := hlog.tendsto_div_nhds_zero.const_mul 4
  have hConst := hBase.const_div_atTop (2*Real.log a)
  rw [mul_zero] at hErr₀ hMain
  have h := (hErr₀.add hMain).sub hConst
  rw [add_zero,sub_zero] at h
  apply (isLittleO_iff_tendsto' ?_).mpr
  · apply h.congr
    intro g
    simp only [Function.comp_apply,div_eq_mul_inv]
    ring
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    intro hzero
    have hpos : 0 < Real.log (g:ℝ) := Real.log_pos (by exact_mod_cast (show 1<g by omega))
    exact (hpos.ne' hzero).elim

/-- The original waist cutoff is sublogarithmic in the moving cusp regime. -/
theorem moving_edge_waist_cutoff_sublog (c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝[>] (0:ℝ)))
    (hlog : (fun g : ℕ => Real.log (1/c g)) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a : ℝ) (ha : 0 < a) :
    (fun g => edgeWaistCutoff a (c g)) =o[atTop] (fun g => Real.log (g:ℝ)) :=
  moving_edge_cutoff_sublog c hc hlog a ha

/-- The original growing-waist Campbell bound, normalized by the product
of the one-dimensional reference integrals for the given rectangles. -/
private theorem moving_edge_waist_window_moments {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (r : ℕ) (a₀ : ℝ) (ha₀ : 0 < a₀) (J : ℕ → Fin r → Set ℝ)
    (hMeas : ∀ᶠ g in atTop, ∀ i, MeasurableSet (J g i))
    (hInclude : ∀ᶠ g in atTop, ∀ i, J g i ⊆ Icc 0 (edgeWaistCutoff a₀ (cuspScale g (n g))))
    (ρ : Fin r → ℝ) (hM : ∀ i, Tendsto
      (fun g => edgeIntensityConstant*(cuspScale g (n g))^2*(∫ s in J g i, Real.sinh (s/2)))
      atTop (𝓝 (ρ i))) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (windowCount T X (edgeWaistCutoff a₀ (cuspScale g (n g))) (J g) : ℝ≥0∞) ∂wpProbability G g (n g))
      atTop (𝓝 (ENNReal.ofReal (∏ i, ρ i))) := by
  let c g := cuspScale g (n g)
  let S g := edgeWaistCutoff a₀ (c g)
  let M g i := edgeIntensityConstant*(c g)^2 * (∫ s in J g i, Real.sinh (s/2))
  let ref g := movingEdgeCampbellPrefactor G g (n g) r * ∏ i, ∫ s in J g i, 2*Real.sinh (s/2)
  let target := ∏ i, ρ i
  have hcR : Tendsto c atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hpos
  have hn := weak_moving_cusps_tendsto n hpos hlog
  have hd : Tendsto (fun g : ℕ => (n g:ℝ)/g) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun g => by positivity)) ?_ hc
    filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    have hg₁ : (1:ℝ) ≤ g := by exact_mod_cast hg
    have hSqrt : 0 < Real.sqrt (g:ℝ) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hg₁)
    have hSqrtLe : Real.sqrt (g:ℝ) ≤ g := by
      rw [Real.sqrt_le_iff]
      · refine ⟨by positivity,?_⟩
        nlinarith only [mul_nonneg (sub_nonneg.mpr hg₁) (Nat.cast_nonneg (α:=ℝ) g)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hSqrt hSqrtLe
  have hMark : ∀ᶠ g in atTop, ((n g-r:ℕ):ℝ) ≤ Real.sqrt g := by
    filter_upwards [eventually_ge_atTop (1:ℕ),hc.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))]
      with g hg hCG
    have hSqrt : 0 < Real.sqrt (g:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<g by omega))
    have hN : (n g:ℝ) ≤ Real.sqrt g := by
      exact ((div_lt_iff₀ hSqrt).mp hCG).le.trans_eq (one_mul _)
    exact (by exact_mod_cast (Nat.sub_le (n g) r) : ((n g-r:ℕ):ℝ) ≤ n g).trans hN
  have hUpper (b : ℝ) : ∀ᶠ g in atTop, b*(c g)^2 < 1/4 :=
    ((waist_threshold_scale_tendsto b).comp hcR).eventually
      (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))
  have hSpos : ∀ᶠ g in atTop, 0 ≤ S g := by
    filter_upwards [hpos,hUpper a₀] with g hg ht
    exact (actual_waist_threshold_exact _ _ ha₀ hg ht).1.le
  have hRef : Tendsto ref atTop (𝓝 target) := by
    have hQ := moving_edge_campbell_prefactor_limit G n hn hd r
    have hP := tendsto_finsetProd Finset.univ (fun i _ => hM i)
    have hh := hQ.mul hP
    rw [one_mul] at hh
    apply hh.congr'
    filter_upwards [hpos] with g hg
    have hK : 0 < edgeIntensityConstant*(c g)^2/2 := by unfold edgeIntensityConstant; positivity
    have hProd : (edgeIntensityConstant*(c g)^2/2)^r *
        (∏ i, ∫ s in J g i, 2*Real.sinh (s/2)) = ∏ i, M g i := by
      calc
        _ = ∏ i, (edgeIntensityConstant*(c g)^2/2)*(∫ s in J g i, 2*Real.sinh (s/2)) := by
          rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i _
          rw [integral_const_mul]
          dsimp [M]
          ring
    change movingEdgeCampbellPrefactor G g (n g) r /
      (edgeIntensityConstant*(c g)^2/2)^r * (∏ i, M g i) = ref g
    rw [←hProd,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hK.ne')]
  obtain ⟨C,hC,g₀,hBound⟩ := moving_edge_campbell_growing_rectangle T MI r
  let ε g := C*((((n g-r:ℕ):ℝ)+1)/g)*(1+r*S g)^(r+2)
  have hε : Tendsto ε atTop (𝓝 0) :=
    moving_edge_campbell_boundary_error_tendsto_zero C hC.le r n S hMark hSpos
      (moving_edge_cutoff_sublog c hcR hlog a₀ ha₀)
  have hL := (((tendsto_const_nhds (x:=(1:ℝ))).sub hε).mul hRef)
  have hH := (((tendsto_const_nhds (x:=(1:ℝ))).add hε).mul hRef)
  simp only [sub_zero,add_zero,one_mul] at hL hH
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((ENNReal.continuous_ofReal.tendsto _).comp hL)
    ((ENNReal.continuous_ofReal.tendsto _).comp hH)
  · filter_upwards [eventually_ge_atTop g₀,hn.eventually_ge_atTop (2*r),hMark,hSpos,hInclude,hMeas]
      with g hg hN hMk hSg hI hJ
    exact (hBound g (n g) hg hN hMk (S g) hSg (J g) hJ hI).1
  · filter_upwards [eventually_ge_atTop g₀,hn.eventually_ge_atTop (2*r),hMark,hSpos,hInclude,hMeas]
      with g hg hN hMk hSg hI hJ
    exact (hBound g (n g) hg hN hMk (S g) hSg (J g) hJ hI).2

/-- Same-source ordered disjoint mixed upper-tail moments of all fixed
orders, on the genuine growing inverse waist cutoffs. This conclusion
supplies the Campbell contribution to the good-pants argument. -/
theorem moving_edge_ordered_disjoint_tail_moments {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (r : ℕ) (a₀ : ℝ) (ha₀ : 0 < a₀) (a : Fin r → ℝ) (ha : ∀ i, a₀ ≤ a i) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (windowCount T X (edgeWaistCutoff a₀ (cuspScale g (n g)))
        (fun i => Icc 0 (edgeWaistCutoff (a i) (cuspScale g (n g)))) : ℝ≥0∞) ∂wpProbability G g (n g))
      atTop (𝓝 (ENNReal.ofReal (∏ i, edgeIntensityConstant/a i))) := by
  let c g := cuspScale g (n g)
  let S g := edgeWaistCutoff a₀ (c g)
  let J g i := Icc (0:ℝ) (edgeWaistCutoff (a i) (c g))
  have hcR : Tendsto c atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hpos
  have hUpper (b : ℝ) : ∀ᶠ g in atTop, b*(c g)^2 < 1/4 :=
    ((waist_threshold_scale_tendsto b).comp hcR).eventually
      (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hAll : ∀ᶠ g in atTop, ∀ i, (a i)*(c g)^2 < 1/4 :=
    Filter.eventually_all.mpr (fun i => hUpper (a i))
  have hInclude : ∀ᶠ g in atTop, ∀ i, J g i ⊆ Icc (0:ℝ) (S g) := by
    filter_upwards [hpos,hUpper a₀,hAll] with g hg ht hA
    intro i s hs
    have h₀ := actual_waist_threshold_exact _ _ ha₀ hg ht
    have hi := actual_waist_threshold_exact _ _ (ha₀.trans_le (ha i)) hg (hA i)
    refine ⟨hs.1,hs.2.trans ?_⟩
    by_contra! hh
    have hlt := waistProfile_strictAntiOn h₀.1.le hi.1.le hh
    rw [hi.2,h₀.2] at hlt
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _))) hlt
  exact moving_edge_waist_window_moments T MI n hc hpos hlog r a₀ ha₀ J
    (Eventually.of_forall fun _ _ => measurableSet_Icc) hInclude
    (fun i => edgeIntensityConstant/a i)
    (fun i => (moving_edge_reference_prefix_limit (a i) (ha₀.trans_le (ha i))).comp hcR)

/-- The inverse physical waist cutoffs preserve the half-open deficit
windows `[a,b)`, with the end `b` excluded exactly. -/
theorem moving_edge_model_interval_Ioc (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (ht : b*c^2 < 1/4) :
    {s : ℝ | 0 ≤ s ∧ a ≤ waistProfile s/c^2 ∧ waistProfile s/c^2 < b} =
      Ioc (edgeWaistCutoff b c) (edgeWaistCutoff a c) := by
  have hb := ha.trans hab
  have hta := (mul_le_mul_of_nonneg_right hab.le (sq_nonneg c)).trans_lt ht
  have hSb := (actual_waist_threshold_exact _ _ hb hc ht).1.le
  rw [show {s : ℝ | 0 ≤ s ∧ a ≤ waistProfile s/c^2 ∧ waistProfile s/c^2 < b} =
      {s : ℝ | 0 ≤ s ∧ a ≤ waistProfile s/c^2} \ {s : ℝ | 0 ≤ s ∧ b ≤ waistProfile s/c^2} by
    ext s
    simp only [mem_ofPred_eq,Set.mem_sdiff]
    constructor
    · rintro ⟨h0,h1,h2⟩
      exact ⟨⟨h0,h1⟩,fun h => (not_le_of_gt h2) h.2⟩
    · rintro ⟨⟨h0,h1⟩,h2⟩
      exact ⟨h0,h1,lt_of_not_ge fun h => h2 ⟨h0,h⟩⟩,
    moving_edge_model_superlevel_Icc a c ha hc hta,moving_edge_model_superlevel_Icc b c hb hc ht]
  ext s
  simp only [Set.mem_sdiff,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩
    exact ⟨lt_of_not_ge fun h => h2 ⟨h0,h⟩,h1⟩
  · rintro ⟨h0,h1⟩
    exact ⟨⟨hSb.trans h0.le,h1⟩,fun hy => (not_le_of_gt h0) hy.2⟩

/-- Actual (K.9) for fixed mixed half-open moving deficit intervals. The
normalization is `κ₀(1/a-1/b)` for each coordinate, with no assumption that
the intervals are pairwise disjoint. -/
theorem moving_edge_ordered_disjoint_interval_moments {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hpos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (r : ℕ) (a₀ : ℝ) (ha₀ : 0 < a₀) (a b : Fin r → ℝ) (ha : ∀ i, a₀ ≤ a i) (hab : ∀ i, a i < b i) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (windowCount T X (edgeWaistCutoff a₀ (cuspScale g (n g)))
        (fun i => Ioc (edgeWaistCutoff (b i) (cuspScale g (n g)))
          (edgeWaistCutoff (a i) (cuspScale g (n g)))) : ℝ≥0∞) ∂wpProbability G g (n g))
      atTop (𝓝 (ENNReal.ofReal (∏ i, (edgeIntensityConstant/a i-edgeIntensityConstant/b i)))) := by
  let c g := cuspScale g (n g)
  let J g i := Ioc (edgeWaistCutoff (b i) (c g)) (edgeWaistCutoff (a i) (c g))
  have hcR : Tendsto c atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hpos
  have hUpper (t : ℝ) : ∀ᶠ g in atTop, t*(c g)^2 < 1/4 :=
    ((waist_threshold_scale_tendsto t).comp hcR).eventually
      (eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hAll : ∀ᶠ g in atTop, ∀ i, (b i)*(c g)^2 < 1/4 :=
    Filter.eventually_all.mpr (fun i => hUpper (b i))
  have hInclude : ∀ᶠ g in atTop, ∀ i, J g i ⊆ Icc 0 (edgeWaistCutoff a₀ (c g)) := by
    filter_upwards [hpos,hUpper a₀,hAll] with g hg ht hB
    intro i s hs
    dsimp only [J] at hs
    rw [← moving_edge_model_interval_Ioc (a i) (b i) (c g) (ha₀.trans_le (ha i)) (hab i) hg (hB i)] at hs
    rw [← moving_edge_model_superlevel_Icc a₀ (c g) ha₀ hg ht]
    exact ⟨hs.1,(ha i).trans hs.2.1⟩
  refine moving_edge_waist_window_moments T MI n hc hpos hlog r a₀ ha₀ J
    (Eventually.of_forall fun _ _ => measurableSet_Ioc) hInclude _ ?_
  intro i
  have ha' := ha₀.trans_le (ha i)
  have hb' := ha'.trans (hab i)
  have h := ((moving_edge_reference_prefix_limit (a i) ha').comp hcR).sub
    ((moving_edge_reference_prefix_limit (b i) hb').comp hcR)
  apply h.congr'
  filter_upwards [hpos,hUpper (b i)] with g hg hB
  have hA := (mul_le_mul_of_nonneg_right (hab i).le (sq_nonneg (c g))).trans_lt hB
  have hSub : Icc 0 (edgeWaistCutoff (b i) (c g)) ⊆ Icc 0 (edgeWaistCutoff (a i) (c g)) := by
    rw [← moving_edge_model_superlevel_Icc (a i) (c g) ha' hg hA,
      ← moving_edge_model_superlevel_Icc (b i) (c g) hb' hg hB]
    exact fun s hs => ⟨hs.1,(hab i).le.trans hs.2⟩
  have hSet : Icc 0 (edgeWaistCutoff (a i) (c g)) \ Icc 0 (edgeWaistCutoff (b i) (c g)) = J g i := by
    dsimp only [J]
    rw [← moving_edge_model_interval_Ioc (a i) (b i) (c g) ha' (hab i) hg hB,
      ← moving_edge_model_superlevel_Icc (a i) (c g) ha' hg hA,
      ← moving_edge_model_superlevel_Icc (b i) (c g) hb' hg hB]
    ext s
    simp only [Set.mem_sdiff,mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h0,h1⟩,h2⟩
      exact ⟨h0,h1,lt_of_not_ge fun hz => h2 ⟨h0,hz⟩⟩
    · rintro ⟨h0,h1,h2⟩
      exact ⟨⟨h0,h1⟩,fun hz => (not_le_of_gt h2) hz.2⟩
  have hInt : IntegrableOn (fun s : ℝ => Real.sinh (s/2)) (Icc 0 (edgeWaistCutoff (a i) (c g))) :=
    (show Continuous (fun s : ℝ => Real.sinh (s/2)) by fun_prop).integrableOn_Icc
  have hI := setIntegral_sdiff measurableSet_Icc hInt hSub
  simp only [hSet] at hI
  change edgeIntensityConstant*(c g)^2*(∫ s in Icc 0 (edgeWaistCutoff (a i) (c g)), Real.sinh (s/2))-
      edgeIntensityConstant*(c g)^2*(∫ s in Icc 0 (edgeWaistCutoff (b i) (c g)), Real.sinh (s/2)) = _
  rw [hI,mul_sub]

end WP.V5.Critical.DisjointPants
