import Papers.WP.Proof.Local.BrownianDynkin
import Papers.WP.Proof.Local.BrownianDyadic

/-!
The bounded potential need not have compact support. First localize the
martingale identity on paths staying inside a compact exhaustion. On each
step, paths leaving the compact can cost at most the size of the step times
the generator bound. The error disappears under dyadic subdivision.
-/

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

local instance BrownianExpectedDriftMeasurable : MeasurableSpace Ω := borel Ω
local instance BrownianExpectedDriftBorel : BorelSpace Ω := ⟨rfl⟩

namespace BrownianEstimates

private theorem step_drift
    (ν : Measure Ω) [IsFiniteMeasure ν]
    {L g : Q → ℝ} (hL : Continuous L) (hLs : HasCompactSupport L)
    (hg : Continuous g) (hgs : HasCompactSupport g) (h0 : ∀ q, 0 ≤ g q)
    {c : ℝ} (hc : 0 ≤ c)
    {C : ℝ} (hC : ∀ q, ‖L q‖ ≤ C)
    {U V W : Set Ω} (hu : MeasurableSet U) (hv : MeasurableSet V)
    (hvu : V ⊆ U) (hwv : W ⊆ V) {a b : ℝ≥0} (hab : a ≤ b)
    (hd : ∀ w ∈ V, ∀ r ≤ b, L (w r) ≤ -(c * g (w r))) :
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
    exact hd w hw _ (by simpa using Real.toNNReal_mono hr.2)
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

private theorem drift_compact
    (B : NativeBrownianLaw Γ) (o : Q) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[nativeBrownianFiltration Γ s] A)
    {F g : Q → ℝ} (hF : Continuous F) (hF0 : ∀ q, 0 ≤ F q)
    (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ F) (z : ℂ))
    (hg : Continuous g) (hgs : HasCompactSupport g) (h0 : ∀ q, 0 ≤ g q)
    {c : ℝ} (hc : 0 ≤ c) (hd : ∀ q, nativeBrownianGenerator Γ F hf q ≤ -(c * g q))
    {K : Set Q} (hK : IsCompact K) :
    let D := fun u : ℝ≥0 => A ∩ {w : Ω | ∀ r ≤ u, w r ∈ K}
    (∫ w in D t, F (w t) ∂B.paths o) + c * (∫ w in D t, occupation g s t w ∂B.paths o) ≤
      ∫ w in D s, F (w s) ∂B.paths o := by
  let D := fun u : ℝ≥0 => A ∩ {w : Ω | ∀ r ≤ u, w r ∈ K}
  let ν := B.paths o
  have : IsProbabilityMeasure ν := B.isProbability o
  have hm (a : ℝ≥0) (ha : s ≤ a) : MeasurableSet[nativeBrownianFiltration Γ a] (D a) :=
    MeasurableSet.inter ((nativeBrownianFiltration Γ).mono ha _ hA)
      (measurable_history hK.isClosed a)
  have hd' (a : ℝ≥0) (ha : s ≤ a) : MeasurableSet (D a) :=
    (nativeBrownianFiltration Γ).le a _ (hm a ha)
  have hmono : Antitone D := by
    intro a b hab w hw
    exact ⟨hw.1, fun r hr => hw.2 r (hr.trans hab)⟩
  obtain ⟨f, hfc, hfs, hp, hfd, hk⟩ := brownian_localization Γ F hF hF0 hf K hK
  let L := nativeBrownianGenerator Γ f hfd
  have hL : Continuous L := nativeBrownianGenerator_continuous Γ f hfd
  have hLs : HasCompactSupport L := brownian_generator_support Γ f hfd hfs
  obtain ⟨C, hC⟩ := hLs.exists_bound_of_continuous hL
  let X := fun u : ℝ≥0 => ∫ w in D u, F (w u) ∂ν
  let Y := fun u : ℝ≥0 => c * (∫ w in D t, occupation g s u w ∂ν)
  have hx (u : ℝ≥0) (hu : s ≤ u) : X u = ∫ w in D u, f (w u) ∂ν :=
    setIntegral_congr_fun (hd' u hu) fun w hw => (hk _ (hw.2 u le_rfl)).1.symm
  have hys : Y s = 0 := by simp [Y, occupation]
  change X t + Y t ≤ X s
  rw [← sub_zero (Y t), ← hys]
  apply telescope hst X Y (fun a => ν.real (D a)) C
  intro a b ha hab hb
  have ha' := hd' a ha
  have hb' := hd' b (ha.trans hab)
  have h1 := step_drift ν hL hLs hg hgs h0 hc hC ha' hb' (hmono hab) (hmono hb) hab
    (fun w hw r hr => (hk _ (hw.2 r hr)).2.trans_le (hd _))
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

/-- A conditional bound on the occupation integral. The only probabilistic
input is the martingale problem on compact tests in the original quotient. -/
theorem expected_drift
    (B : NativeBrownianLaw Γ) (o : Q) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[nativeBrownianFiltration Γ s] A)
    {F g : Q → ℝ} (hF : Continuous F) (hF0 : ∀ q, F q ∈ Icc (0 : ℝ) 1)
    (hf : ∀ z : ℍ, ContDiffAt ℝ 2 (realComplexLift Γ F) (z : ℂ))
    (hg : Continuous g) (hgs : HasCompactSupport g) (h0 : ∀ q, 0 ≤ g q)
    {c : ℝ} (hc : 0 ≤ c) (hd : ∀ q, nativeBrownianGenerator Γ F hf q ≤ -(c * g q)) :
    (∫ w in A, F (w t) ∂B.paths o) + c * (∫ w in A, occupation g s t w ∂B.paths o) ≤
      ∫ w in A, F (w s) ∂B.paths o := by
  have := B.isProbability o
  let K := CompactExhaustion.choice Q
  let D := fun u : ℝ≥0 => fun n : ℕ => A ∩ {w : Ω | ∀ r ≤ u, w r ∈ K n}
  have ht (u : ℝ≥0) (f : Ω → ℝ) (hi : Integrable f (B.paths o)) :
      Tendsto (fun n => ∫ w in D u n, f w ∂B.paths o) atTop
        (𝓝 (∫ w in A, f w ∂B.paths o)) := by
    have hm (n : ℕ) : MeasurableSet (D u n) :=
      MeasurableSet.inter ((nativeBrownianFiltration Γ).le s _ hA)
        ((nativeBrownianFiltration Γ).le u _ (measurable_history (K.isCompact n).isClosed u))
    have hmono : Monotone (D u) := by
      intro m n hmn w hw
      exact ⟨hw.1, fun r hr => K.subset hmn (hw.2 r hr)⟩
    have he : (⋃ n, D u n) = A := by
      ext w
      constructor
      · intro hw
        obtain ⟨n, hn⟩ := mem_iUnion.mp hw
        exact hn.1
      · intro hw
        obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact
          ((isCompact_Icc (a := (0 : ℝ≥0)) (b := u)).image w.continuous)
        exact mem_iUnion.mpr ⟨n, hw, fun r hr =>
          hn (mem_image_of_mem w (show r ∈ Icc (0 : ℝ≥0) u from ⟨bot_le, hr⟩))⟩
    simpa only [he] using tendsto_setIntegral_of_monotone hm hmono hi.integrableOn
  have hi (u : ℝ≥0) := eval_int (B.paths o) hF
    ⟨1, fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hF0 q).1]; exact (hF0 q).2⟩ u
  exact le_of_tendsto_of_tendsto'
    ((ht t _ (hi t)).add ((ht t _ (occ_int (B.paths o) hg hgs hst)).const_mul c))
    (ht s _ (hi s)) (fun n =>
      drift_compact B o hst hA hF (fun q => (hF0 q).1) hf hg hgs h0 hc hd (K.isCompact n))

end BrownianEstimates
end WP.V5.Local.ConformalWitness.AnchoredHull
