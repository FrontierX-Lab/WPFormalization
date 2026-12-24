import Papers.WP.Proof.Local.BrownianDynkin
import Papers.WP.Proof.Local.BrownianDyadic

/-! Localized drift on paths avoiding an open set during a given time interval. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology ContDiff Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]

local notation "Q" => OrbitSurface Γ
local notation "Ω" => NativeBrownianPath Γ

local instance survivalMeasurable : MeasurableSpace Ω := borel Ω
local instance survivalBorel : BorelSpace Ω := ⟨rfl⟩

namespace BrownianEstimates

theorem measurable_segment {K : Set Q} (hK : IsClosed K) (s u : ℝ≥0) :
    MeasurableSet[nativeBrownianFiltration Γ u] {w : Ω | ∀ r ∈ Icc s u, w r ∈ K} := by
  obtain ⟨d, hd, he⟩ := TopologicalSpace.exists_countable_dense (Icc s u)
  have : Countable d := hd.to_subtype
  have hEq : {w : Ω | ∀ r ∈ Icc s u, w r ∈ K} =
      ⋂ i : d, {w : Ω | w i.val.val ∈ K} := by
    ext w
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h i => h _ i.val.property, ?_⟩
    intro h r hr
    have hsub : d ⊆ (fun t : Icc s u => w t.val) ⁻¹' K :=
      fun t ht => h ⟨t, ht⟩
    exact closure_minimal hsub (hK.preimage (w.continuous.comp continuous_subtype_val))
      (he ⟨r, hr⟩)
  rw [hEq]
  refine MeasurableSet.iInter fun i => ?_
  exact (nativeBrownianFiltration Γ).mono i.val.property.2 _
    ((eval_measurable i.val.val) hK.measurableSet)

private theorem survival_step
    (ν : Measure Ω) [IsFiniteMeasure ν]
    {L g : Q → ℝ} (hL : Continuous L) (hLs : HasCompactSupport L)
    (hg : Continuous g) (hgs : HasCompactSupport g) (h0 : ∀ q, 0 ≤ g q)
    {c : ℝ} (hc : 0 ≤ c)
    {C : ℝ} (hC : ∀ q, ‖L q‖ ≤ C)
    {U V W : Set Ω} (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hvu : V ⊆ U) (hwv : W ⊆ V) {a b : ℝ≥0} (hab : a ≤ b)
    (hd : ∀ w ∈ V, ∀ r, a ≤ r → r ≤ b → L (w r) ≤ -(c * g (w r))) :
    (∫ w in U, occupation L a b w ∂ν) + c * (∫ w in W, occupation g a b w ∂ν) ≤
      C * ((b : ℝ) - a) * (ν.real U - ν.real V) := by
  have hab' : (a : ℝ) ≤ b := hab
  have hi := occ_int ν hL hLs hab
  have hj := occ_int ν hg hgs hab
  have hsub := setIntegral_mono_set (hj.integrableOn (s := V))
    (Eventually.of_forall (occ_nonneg h0 hab)) (Eventually.of_forall hwv)
  have h1 : (∫ w in V, occupation L a b w ∂ν) ≤
      ∫ w in V, -(c * occupation g a b w) ∂ν := by
    apply setIntegral_mono_on hi.integrableOn ((hj.const_mul c).neg.integrableOn) hv
    intro w hw
    change occupation L a b w ≤ -(c * occupation g a b w)
    unfold occupation
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hab' (occ_interval hL _ _ w)
      ((occ_interval hg _ _ w).const_mul c).neg ?_
    intro r hr
    exact hd w hw _ (by simpa using Real.toNNReal_mono hr.1)
      (by simpa using Real.toNNReal_mono hr.2)
  rw [integral_neg, integral_const_mul] at h1
  have h2 : (∫ w in U \ V, occupation L a b w ∂ν) ≤
      ∫ _ in U \ V, ((b : ℝ) - a) * C ∂ν := by
    refine setIntegral_mono_on hi.integrableOn (integrable_const _) (hu.diff hv) ?_
    intro w _
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hab' (occ_interval hL _ _ w)
      intervalIntegrable_const (fun _ _ => (le_abs_self _).trans (hC _))
  rw [setIntegral_sdiff hv hi.integrableOn hvu, setIntegral_const, measureReal_sdiff hvu hv,
    smul_eq_mul] at h2
  linear_combination h1 + h2 + mul_le_mul_of_nonneg_left hsub hc

variable [IsCancelSMul Γ ℍ]

theorem stopped_compact
    (B : NativeBrownianLaw Γ) (o : Q) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[nativeBrownianFiltration Γ s] A)
    {F g : Q → ℝ} (hF : Continuous F) (hF0 : ∀ q, 0 ≤ F q)
    (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ F) (z : ℂ))
    (hg : Continuous g) (hgs : HasCompactSupport g) (h0 : ∀ q, 0 ≤ g q)
    {c : ℝ} (hc : 0 ≤ c) {K : Set Q} (hK : IsCompact K)
    (hd : ∀ q ∈ K, nativeBrownianGenerator Γ F hf q ≤ -(c * g q)) :
    let D := fun u : ℝ≥0 => A ∩ {w : Ω | ∀ r ∈ Icc s u, w r ∈ K}
    (∫ w in D t, F (w t) ∂B.paths o) + c * (∫ w in D t, occupation g s t w ∂B.paths o) ≤
      ∫ w in D s, F (w s) ∂B.paths o := by
  let D := fun u : ℝ≥0 => A ∩ {w : Ω | ∀ r ∈ Icc s u, w r ∈ K}
  let ν := B.paths o
  have : IsProbabilityMeasure ν := B.isProbability o
  have hm (a : ℝ≥0) (ha : s ≤ a) : MeasurableSet[nativeBrownianFiltration Γ a] (D a) :=
    MeasurableSet.inter ((nativeBrownianFiltration Γ).mono ha _ hA)
      (measurable_segment hK.isClosed s a)
  have hd' (a : ℝ≥0) (ha : s ≤ a) : MeasurableSet (D a) :=
    (nativeBrownianFiltration Γ).le a _ (hm a ha)
  have hmono : Antitone D := by
    intro a b hab w hw
    exact ⟨hw.1, fun r hr => hw.2 r ⟨hr.1, hr.2.trans hab⟩⟩
  obtain ⟨f, hfc, hfs, hp, hfd, hk⟩ := brownian_localization Γ F hF hF0 hf K hK
  let L := nativeBrownianGenerator Γ f hfd
  have hL : Continuous L := nativeBrownianGenerator_continuous Γ f hfd
  have hLs : HasCompactSupport L := brownian_generator_support Γ f hfd hfs
  obtain ⟨C, hC⟩ := hLs.exists_bound_of_continuous hL
  let X := fun u : ℝ≥0 => ∫ w in D u, F (w u) ∂ν
  let Y := fun u : ℝ≥0 => c * (∫ w in D t, occupation g s u w ∂ν)
  have hx (u : ℝ≥0) (hu : s ≤ u) : X u = ∫ w in D u, f (w u) ∂ν :=
    setIntegral_congr_fun (hd' u hu) fun w hw => (hk _ (hw.2 u ⟨hu, le_rfl⟩)).1.symm
  have hys : Y s = 0 := by simp [Y, occupation]
  change X t + Y t ≤ X s
  rw [← sub_zero (Y t), ← hys]
  apply telescope hst X Y (fun a => ν.real (D a)) C
  intro a b ha hab hb
  have ha' := hd' a ha
  have hb' := hd' b (ha.trans hab)
  have h1 := survival_step ν hL hLs hg hgs h0 hc hC ha' hb' (hmono hab) (hmono hb) hab
    (fun w hw r h1 h2 => by
      have hr := hw.2 r ⟨ha.trans h1, h2⟩
      exact (hk _ hr).2.trans_le (hd _ hr))
  have h2 : (∫ w in D a, f (w b) ∂ν) - (∫ w in D a, f (w a) ∂ν) =
      ∫ w in D a, occupation L a b w ∂ν := dynkin B o f hfc hfs hfd hab (hm a ha)
  have hi := eval_int ν hfc (hfs.exists_bound_of_continuous hfc) b
  have h3 : X b ≤ ∫ w in D a, f (w b) ∂ν := by
    rw [hx b (ha.trans hab)]
    exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => hp _)
      (Eventually.of_forall (hmono hab))
  have h4 : Y b - Y a = c * (∫ w in D t, occupation g a b w ∂ν) := by
    dsimp [Y]
    rw [sub_eq_iff_eq_add', ← mul_add, ← integral_add (occ_int ν hg hgs ha).integrableOn
      (occ_int ν hg hgs hab).integrableOn]
    simp_rw [occ_add hg]
  rw [h4, hx a ha]
  linarith

private theorem survival_mass
    (B : NativeBrownianLaw Γ) (o : Q) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[nativeBrownianFiltration Γ s] A)
    {F g : Q → ℝ} (hF : Continuous F) (hF0 : ∀ q, 0 ≤ F q)
    (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ F) (z : ℂ))
    (hg : Continuous g) (hgs : HasCompactSupport g) (h0 : ∀ q, 0 ≤ g q)
    {c : ℝ} (hc : 0 ≤ c) {K : Set Q} (hK : IsCompact K)
    (hd : ∀ q ∈ K, nativeBrownianGenerator Γ F hf q ≤ -(c * g q))
    (hb : ∀ q ∈ K, 1 ≤ F q + g q)
    {ε : ℝ} (hε : 0 ≤ ε) (hi : ∀ w ∈ A, w s ∈ K → F (w s) ≤ ε)
    (ht : c * ((t : ℝ) - s) = 1) :
    (B.paths o).real (A ∩ {w : Ω | ∀ r ∈ Icc s t, w r ∈ K}) ≤ 2 * ε := by
  let D := fun u : ℝ≥0 => A ∩ {w : Ω | ∀ r ∈ Icc s u, w r ∈ K}
  let ν := B.paths o
  have : IsProbabilityMeasure ν := B.isProbability o
  have hm (u : ℝ≥0) (hu : s ≤ u) : MeasurableSet (D u) :=
    (nativeBrownianFiltration Γ).le u _ (MeasurableSet.inter
      ((nativeBrownianFiltration Γ).mono hu _ hA) (measurable_segment hK.isClosed s u))
  obtain ⟨f, hfc, hfs, hp, _, hk⟩ := brownian_localization Γ F hF hF0 hf K hK
  have hi' (u : ℝ≥0) := eval_int ν hfc (hfs.exists_bound_of_continuous hfc) u
  have hstart : (∫ w in D s, F (w s) ∂ν) ≤ ε := by
    rw [show (∫ w in D s, F (w s) ∂ν) = ∫ w in D s, f (w s) ∂ν from
      setIntegral_congr_fun (hm s le_rfl) fun w hw => (hk _ (hw.2 s ⟨le_rfl, le_rfl⟩)).1.symm]
    calc
      _ ≤ ∫ _ in D s, ε ∂ν := by
        apply setIntegral_mono_on (hi' s).integrableOn (integrable_const _) (hm s le_rfl)
        intro w hw
        have h := hw.2 s ⟨le_rfl, le_rfl⟩
        exact (hk _ h).1.trans_le (hi w hw.1 h)
      _ ≤ ε := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left hε measureReal_le_one
  have hupp (u : ℝ≥0) (hu : s ≤ u) :
      (∫ w in D u, F (w u) ∂ν) + c * (∫ w in D u, occupation g s u w ∂ν) ≤ ε :=
    (stopped_compact B o hu hA hF hF0 hf hg hgs h0 hc hK hd).trans hstart
  have hlower (u : ℝ≥0) (hu : s ≤ u) (hut : u ≤ t) :
      ν.real (D t) - ε ≤ ∫ w in D t, g (w u) ∂ν := by
    have hfu : (∫ w in D t, f (w u) ∂ν) ≤ ε := by
      have hsub : D t ⊆ D u := fun w hw =>
        ⟨hw.1, fun r hr => hw.2 r ⟨hr.1, hr.2.trans hut⟩⟩
      refine (setIntegral_mono_set (hi' u).integrableOn
        (Eventually.of_forall fun _ => hp _) (Eventually.of_forall hsub)).trans ?_
      rw [show (∫ w in D u, f (w u) ∂ν) = ∫ w in D u, F (w u) ∂ν from
        setIntegral_congr_fun (hm u hu) fun w hw => (hk _ (hw.2 u ⟨hu, le_rfl⟩)).1]
      exact (le_add_of_nonneg_right (mul_nonneg hc
        (integral_nonneg (occ_nonneg h0 hu)))).trans (hupp u hu)
    have htotal : (∫ _ in D t, (1 : ℝ) ∂ν) ≤ ∫ w in D t, f (w u) + g (w u) ∂ν := by
      apply setIntegral_mono_on (integrable_const _)
        ((hi' u).add (eval_int ν hg (hgs.exists_bound_of_continuous hg) u)).integrableOn
        (hm t hst)
      intro w hw
      have h := hw.2 u ⟨hu, hut⟩
      change 1 ≤ f (w u) + g (w u)
      rw [(hk _ h).1]
      exact hb _ h
    rw [setIntegral_const, smul_eq_mul, mul_one, integral_add (hi' u).integrableOn
      (eval_int ν hg (hgs.exists_bound_of_continuous hg) u).integrableOn] at htotal
    linarith
  have hst' : (s : ℝ) ≤ t := hst
  have hbound : ((t : ℝ) - s) * (ν.real (D t) - ε) ≤
      ∫ w in D t, occupation g s t w ∂ν := by
    unfold occupation
    simp_rw [intervalIntegral.integral_of_le hst']
    have hv := obs_int (ν.restrict (D t)) hg hgs s t
    rw [integral_integral_swap (f := fun (w : Ω) (r : ℝ) => g (w r.toNNReal)) hv,
      ← smul_eq_mul, ← intervalIntegral.integral_const, intervalIntegral.integral_of_le hst']
    apply setIntegral_mono_on (integrable_const _) hv.integral_prod_right measurableSet_Ioc
    intro r hr
    exact hlower _ (by simpa using Real.toNNReal_mono hr.1.le)
      (by simpa using Real.toNNReal_mono hr.2)
  have he := mul_le_mul_of_nonneg_left hbound hc
  rw [← mul_assoc, ht, one_mul] at he
  have hn : 0 ≤ ∫ w in D t, F (w t) ∂ν := integral_nonneg fun _ => hF0 _
  change ν.real (D t) ≤ 2 * ε
  linarith [hupp t hst]

/-- A localized superharmonic barrier. Only its values and generator
outside the target set matter. -/
def ReturnBarriers (U : Set Q) : Prop :=
  ∀ J : Set Q, IsCompact J → ∀ ε : ℝ, 0 < ε →
    ∃ (F g : Q → ℝ) (c : ℝ) (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ F) (z : ℂ)),
      Continuous F ∧ (∀ q, 0 ≤ F q) ∧ Continuous g ∧ HasCompactSupport g ∧
      (∀ q, 0 ≤ g q) ∧ 0 < c ∧
      (∀ q ∉ U, nativeBrownianGenerator Γ F hf q ≤ -(c * g q)) ∧
      (∀ q ∉ U, 1 ≤ F q + g q) ∧ ∀ q ∈ J, q ∉ U → F q ≤ ε

theorem returns_of_barriers
    (B : NativeBrownianLaw Γ) (o : Q) {U : Set Q} (hU : IsOpen U)
    (h : ReturnBarriers U) (s : ℝ≥0) (J : Set Q) (hJ : IsCompact J) :
    ∀ᵐ w ∂B.paths o, w s ∈ J → ∃ t ≥ s, w t ∈ U := by
  let ν := B.paths o
  have : IsProbabilityMeasure ν := B.isProbability o
  let A := {w : Ω | w s ∈ J}
  have hA : MeasurableSet[nativeBrownianFiltration Γ s] A :=
    (eval_measurable s) hJ.measurableSet
  let E := {w : Ω | ¬ (w s ∈ J → ∃ t ≥ s, w t ∈ U)}
  rw [ae_iff]
  change ν E = 0
  apply (measureReal_eq_zero_iff (μ := ν) (s := E)).mp
  by_contra hn
  have hε : 0 < ν.real E / 3 := div_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hn))
    (by norm_num)
  obtain ⟨F,g,c,hf,hF,hF0,hg,hgs,h0,hc,hd,hb,hi⟩ := h J hJ _ hε
  let t := s + (c⁻¹).toNNReal
  have hst : s ≤ t := le_add_of_nonneg_right bot_le
  have ht : c * ((t : ℝ) - s) = 1 := by
    simp [t, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), hc.ne']
  let K := CompactExhaustion.choice Q
  let D := fun n : ℕ => A ∩ {w : Ω | ∀ r ∈ Icc s t, w r ∈ K n ∩ Uᶜ}
  have hK (n : ℕ) : IsCompact (K n ∩ Uᶜ) := (K.isCompact n).inter_right hU.isClosed_compl
  have hm (n : ℕ) : MeasurableSet (D n) := MeasurableSet.inter
    ((nativeBrownianFiltration Γ).le s _ hA)
    ((nativeBrownianFiltration Γ).le t _ (measurable_segment (hK n).isClosed s t))
  have hmono : Monotone D := by
    intro m n hmn w hw
    exact ⟨hw.1, fun r hr => ⟨K.subset hmn (hw.2 r hr).1, (hw.2 r hr).2⟩⟩
  have hsub : E ⊆ ⋃ n, D n := by
    intro w hw
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact
      ((isCompact_Icc (a := s) (b := t)).image w.continuous)
    refine mem_iUnion.mpr ⟨n, ?_, fun r hr =>
      ⟨hn (mem_image_of_mem w hr), fun hrU => hw (fun _ => ⟨r, hr.1, hrU⟩)⟩⟩
    exact by_contra fun he => hw (fun h => False.elim (he h))
  have hlim : Tendsto (fun n => ν.real (D n)) atTop (𝓝 (ν.real (⋃ n, D n))) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      tendsto_setIntegral_of_monotone hm hmono (integrable_const (μ := ν) (1 : ℝ)).integrableOn
  have hmass : ν.real E ≤ 2 * (ν.real E / 3) := by
    refine (measureReal_mono hsub).trans (le_of_tendsto' hlim ?_)
    exact fun n => survival_mass B o hst hA hF hF0 hf hg hgs h0 hc.le (hK n)
      (fun q hq => hd q hq.2) (fun q hq => hb q hq.2) hε.le
      (fun w hw hq => hi _ hw hq.2) ht
  linarith

/-- Countable exhaustion of the initial point at each integer time
suffices for recurrence along the entire continuous path. -/
theorem frequently_of_barriers
    (B : NativeBrownianLaw Γ) (o : Q) {U : Set Q} (hU : IsOpen U)
    (h : ReturnBarriers U) :
    ∀ᵐ w ∂B.paths o, ∃ᶠ t : ℝ≥0 in atTop, w t ∈ U := by
  let K := CompactExhaustion.choice Q
  have hall : ∀ᵐ w ∂B.paths o, ∀ n k : ℕ, w n ∈ K k → ∃ t ≥ (n : ℝ≥0), w t ∈ U :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun k =>
      returns_of_barriers B o hU h n _ (K.isCompact k)
  filter_upwards [hall] with w hw
  rw [frequently_atTop]
  intro a
  obtain ⟨n, hn⟩ := exists_nat_ge a
  obtain ⟨k, hk⟩ := K.exists_superset_of_isCompact (isCompact_singleton (x := w n))
  obtain ⟨t, ht, hu⟩ := hw n k (hk (mem_singleton _))
  exact ⟨t, hn.trans ht, hu⟩

end BrownianEstimates
end WP.V5.Local.ConformalWitness.AnchoredHull
