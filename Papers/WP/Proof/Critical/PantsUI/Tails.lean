import Papers.WP.Proof.Critical.PantsUI.Moments
import Papers.WP.Proof.Critical.PantsEnergy.Process

/-! Varying-source L1-tail control for the FULL physical pants counts and
ALL literal energy thresholds below a fixed quarter-buffer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.PantsUI
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Stage1.PantsTrimming WP.V5.Stage1.PantsEnergy
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology ENNReal
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

lemma nat_count_l1_tail_le_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω→ℕ) (K : ℕ) :
    (∫⁻X,if K<N X then (N X:ℝ≥0∞) else 0 ∂μ) ≤
      (∫⁻X,(N X:ℝ≥0∞)^2 ∂μ)/((K+1:ℕ):ℝ≥0∞) := by
  have hd0 : ((K+1:ℕ):ℝ≥0∞) ≠ 0 := by positivity
  have hdt : ((K+1:ℕ):ℝ≥0∞) ≠ ⊤ := by finiteness
  calc
    _ ≤ ∫⁻X,(N X:ℝ≥0∞)^2/((K+1:ℕ):ℝ≥0∞) ∂μ := by
      apply lintegral_mono
      intro X
      change (if K<N X then (N X:ℝ≥0∞) else 0) ≤ (N X:ℝ≥0∞)^2/((K+1:ℕ):ℝ≥0∞)
      split_ifs with h
      · apply (ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt)).2
        rw [pow_two]
        gcongr
        exact_mod_cast (show K+1 ≤ N X by omega)
      · exact bot_le
    _ = _ := by
      simp only [div_eq_mul_inv]
      exact lintegral_mul_const' _ _ (by
        exact ENNReal.inv_ne_top.mpr hd0)

lemma literal_energyCount_le_physical_cutoff {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (t S : ℝ)
    (hS : ∀s : ℝ,modelEnergy s ≤ t → s ≤ S) (a : ℝ) (ha : a≤t) :
    pantsEnergyCount H X a ≤ H.pantsCount X S := by
  classical
  let f : {γ : H.Primitive g n X // modelEnergy (H.length γ)≤a ∧
      ∃U : Finset (Fin n),H.planarSide γ=some U ∧ U.card=2} →
      {γ : H.Primitive g n X // γ∈H.shortPlanar X 2 S} :=
    fun γ => ⟨γ.val,(H.mem_shortPlanar X 2 S γ.val).mpr
      ⟨hS _ (γ.property.1.trans ha),γ.property.2⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    have hv := congrArg (fun γ : {γ : H.Primitive g n X // γ∈H.shortPlanar X 2 S} => γ.val) h
    change a.val=b.val at hv
    exact Subtype.ext hv
  have h := Nat.card_le_card_of_injective f hf
  change pantsEnergyCount H X a ≤ Nat.card {γ : H.Primitive g n X // γ∈H.shortPlanar X 2 S} at h
  have he : Nat.card {γ : H.Primitive g n X // γ∈H.shortPlanar X 2 S}=H.pantsCount X S := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    symm
    change H.planarCount X 2 S=(H.shortPlanar X 2 S).card
    exact H.planarCount_eq_card X 2 S
  exact h.trans_eq he

variable (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
include A AC Cuts

/-- A single second-moment constant controls ALL truncation caps at the
same eventual genus, on the ORIGINAL varying WP probability spaces. -/
theorem physical_pants_uniform_L1_tail_bound (MI : MirzakhaniIntegration G H T)
    (L : ℝ) (hL : 0≤L) (c : ℝ) (hc : 0<c) :
    ∃ B : ℝ,0<B ∧ ∀n : ℕ→ℕ,
      Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∀ᶠg in atTop,∀K : ℕ,
        (∫⁻X : G.Moduli g (n g) (fun _ => 0),
          if K<H.pantsCount X L then (H.pantsCount X L:ℝ≥0∞) else 0
          ∂wpProbability G g (n g)) ≤ ENNReal.ofReal (B/((K+1:ℕ):ℝ)) := by
  obtain ⟨B,hB,hbound⟩ := full_pants_second_moment_uniform_bound A T AC Cuts MI L hL c hc
  refine ⟨B,hB,?_⟩
  intro n hn
  filter_upwards [hbound n hn] with g hg K
  apply (nat_count_l1_tail_le_square (wpProbability G g (n g)) (fun X => H.pantsCount X L) K).trans
  calc
    _ ≤ ENNReal.ofReal B/((K+1:ℕ):ℝ≥0∞) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity)]
      simp only [ENNReal.ofReal_natCast]

/-- Asymptotic uniform integrability of the SOURCE Z_X(a), for ALL a below
one fixed t<1/4. K0 is chosen BEFORE ALL critical cusp sequences; the eventual
genus precedes ALL energy thresholds a<=t and ALL larger integer caps. -/
theorem literal_energy_counts_asymptotic_uniform_integrability
    (MI : MirzakhaniIntegration G H T) (t : ℝ) (ht : t<1/4)
    (c : ℝ) (hc : 0<c) (ε : ℝ) (hε : 0<ε) :
    ∃ K0 : ℕ,∀n : ℕ→ℕ,
      Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c) →
      ∀ᶠg in atTop,∀a : ℝ,a≤t → ∀K : ℕ,K0≤K →
        (Measurable (fun X : G.Moduli g (n g) (fun _ => 0) => pantsEnergyCount H X a)) ∧
        (∫⁻X : G.Moduli g (n g) (fun _ => 0),
          if K<pantsEnergyCount H X a then (pantsEnergyCount H X a:ℝ≥0∞) else 0
          ∂wpProbability G g (n g)) ≤ ENNReal.ofReal ε := by
  obtain ⟨S,hS,hcut⟩ := modelEnergy_bounded_waists t ht
  obtain ⟨B,hB,hbound⟩ := physical_pants_uniform_L1_tail_bound A T AC Cuts MI S hS.le c hc
  obtain ⟨K0,hK0⟩ := exists_nat_gt (B/ε)
  refine ⟨K0,?_⟩
  intro n hn
  filter_upwards [hbound n hn] with g hg a ha K hK
  refine ⟨pantsEnergyCount_measurable_below_quarter H a (ha.trans_lt ht),?_⟩
  have hdom : ∀X : G.Moduli g (n g) (fun _ => 0),
      pantsEnergyCount H X a ≤ H.pantsCount X S :=
    fun X => literal_energyCount_le_physical_cutoff X t S hcut a ha
  calc
    _ ≤ ∫⁻X : G.Moduli g (n g) (fun _ => 0),
        if K<H.pantsCount X S then (H.pantsCount X S:ℝ≥0∞) else 0
        ∂wpProbability G g (n g) := by
      apply lintegral_mono
      intro X
      change (if K<pantsEnergyCount H X a then (pantsEnergyCount H X a:ℝ≥0∞) else 0) ≤
        (if K<H.pantsCount X S then (H.pantsCount X S:ℝ≥0∞) else 0)
      by_cases h : K<pantsEnergyCount H X a
      · rw [ite_eq_left h,ite_eq_left (h.trans_le (hdom X))]
        exact_mod_cast hdom X
      · rw [ite_eq_right h]
        exact bot_le
    _ ≤ ENNReal.ofReal (B/((K+1:ℕ):ℝ)) := hg K
    _ ≤ ENNReal.ofReal ε := by
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (by positivity : (0:ℝ)<((K+1:ℕ):ℝ))).mpr
      have hb : B<(K0:ℝ)*ε := (div_lt_iff₀ hε).mp hK0
      have hKK : (K0:ℝ) ≤ K := by exact_mod_cast hK
      simp only [Nat.cast_add,Nat.cast_one]
      nlinarith

end WP.V5.Stage1.PantsUI
