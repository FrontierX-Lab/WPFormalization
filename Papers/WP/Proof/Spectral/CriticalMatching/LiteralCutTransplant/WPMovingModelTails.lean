import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountProbability
import Papers.WP.Proof.Critical.PantsUI.Tails
import Mathlib.Data.Fintype.CardEmbedding

/-! The first-moment discard-to-full-model-tail step following (K.12). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.HeckeProfileProof WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Critical.DisjointPants WP.V5.Stage1.PantsUI
open scoped ENNReal _root_.Topology

/-- An ordered tuple of retained waists gives an original disjoint Campbell
record at every finite order. -/
theorem retained_window_count_bounds {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,uT} G H)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (ht : a*c^2 < 1/4) (r m : ℕ) (γ : Fin m → H.Primitive g n X) (hγ : Function.Injective γ)
    (hShort : ∀ i, modelEnergy (H.length (γ i)) ≤ 1/4-a*c^2)
    (hCusp : ∀ i, ∃ U : Finset (Fin n), H.planarSide (γ i) = some U ∧ U.card = 2)
    (hDis : ∀ i j, i ≠ j → T.disjoint (γ i) (γ j)) :
    m ≤ pantsEnergyCount H X (1/4-a*c^2) ∧
    m.descFactorial r ≤ windowCount T X (edgeWaistCutoff a c) (fun _ : Fin r => Icc 0 (edgeWaistCutoff a c)) := by
  have h₀ : 0 < 1/4-a*c^2 := sub_pos.mpr ht
  have h₁ : 1/4-a*c^2 < 1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hc))
  let _ := pantsEnergyCount_finite H X _ h₀ h₁
  have hFirst : m ≤ pantsEnergyCount H X (1/4-a*c^2) := by
    let f (i : Fin m) : {γ : H.Primitive g n X // modelEnergy (H.length γ) ≤ 1/4-a*c^2 ∧
        ∃ U : Finset (Fin n), H.planarSide γ = some U ∧ U.card = 2} := ⟨γ i,hShort i,hCusp i⟩
    have h := Nat.card_le_card_of_injective f (fun _ _ he => hγ (congrArg Subtype.val he))
    simpa only [Nat.card_fin,pantsEnergyCount] using h
  have hL (i : Fin m) : H.length (γ i) ∈ Icc 0 (edgeWaistCutoff a c) := by
    rw [← moving_edge_model_superlevel_Icc a c ha hc ht]
    refine ⟨(H.length_pos (γ i)).le,(le_div_iff₀ (sq_pos_of_pos hc)).mpr ?_⟩
    have h := hShort i
    rw [modelEnergy_eq_quarter_sub_waistProfile] at h
    linarith
  let p (u : Fin r ↪ Fin m) : H.OrderedPlanarTuple X 2 (edgeWaistCutoff a c) r :=
    ⟨γ ∘ u,hγ.comp u.injective, fun i => (H.mem_shortPlanar X 2 (edgeWaistCutoff a c) _).2
      ⟨(hL (u i)).2, hCusp (u i)⟩⟩
  let f (u : Fin r ↪ Fin m) :
      {p : OrderedTuple T (r:=r) X (edgeWaistCutoff a c) //
        ∀ i, H.length (p.val.val i) ∈ Icc 0 (edgeWaistCutoff a c)} :=
    ⟨⟨p u,fun _ _ h => hDis _ _ (fun he => h (u.injective he))⟩,fun i => hL (u i)⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Function.Embedding.ext
    intro i
    apply hγ
    exact congrArg (fun p => p.val.val.val i) h
  have hSecond := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at hSecond
  exact ⟨hFirst,hSecond⟩

/-- The full moving-model count is uniformly integrable once the original
retained disjoint catalogue has vanishing expected discarded count (K.12).
The good second moment is bounded by the actual verified disjoint Campbell
moment, without a factorial-moment claim for intersecting tuples. -/
theorem wp_moving_model_tail_of_expected_discard
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,uT} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) (a : ℝ) (ha : 0 < a)
    (Gd : ∀ g, G.Moduli g (n g) (fun _ => 0) → ℕ) (hMeas : ∀ᶠ g in atTop, Measurable (Gd g))
    (hGood : ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
      ∃ γ : Fin (Gd g X) → H.Primitive g (n g) X,
        Function.Injective γ ∧
        (∀ i, modelEnergy (H.length (γ i)) ≤ 1/4-a*(cuspScale g (n g))^2) ∧
        (∀ i, ∃ U : Finset (Fin (n g)), H.planarSide (γ i) = some U ∧ U.card = 2) ∧
        (∀ i j, i ≠ j → T.disjoint (γ i) (γ j)))
    (hDiscard : Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        ((pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)-Gd g X:ℕ):ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ g in atTop,
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        let Z := pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)
        if K < Z then (Z:ℝ≥0∞) else 0 ∂wpProbability G g (n g)) ≤ ENNReal.ofReal ε := by
  let c (g : ℕ) := cuspScale g (n g)
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := pantsEnergyCount H X (1/4-a*c g^2)
  let Pair (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    windowCount T X (edgeWaistCutoff a (c g)) (fun _ : Fin 2 => Icc 0 (edgeWaistCutoff a (c g)))
  let μ (g : ℕ) := wpProbability G g (n g)
  let b := edgeIntensityConstant/a
  have hb : 0 ≤ b := by dsimp [b,edgeIntensityConstant]; positivity
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hFirst := moving_edge_full_model_mean T MI n hc hPos hLog a ha
  have hSecond := moving_edge_ordered_disjoint_tail_moments T MI n hc hPos hLog 2 a ha (fun _ => a) (fun _ => le_rfl)
  rw [Fin.prod_univ_two, ← pow_two] at hSecond
  have hZ := hFirst.eventually (gt_mem_nhds (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < b+1) |>.2 (lt_add_one b)))
  have hP := hSecond.eventually (gt_mem_nhds (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < b^2+1) |>.2 (lt_add_one (b^2))))
  have hThreshold := (hc.pow 2).const_mul a
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hThreshold
  intro ε hε
  let B := (b+1)+(b^2+1)
  let δ := ε/4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨K,hK⟩ := exists_nat_gt (B/δ)
  refine ⟨2*K,?_⟩
  filter_upwards [hPos,hMeas,hGood,hZ,hP,hThreshold.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    ENNReal.tendsto_nhds_zero.1 hDiscard _ (ENNReal.ofReal_pos.mpr hδ)]
    with g hPos hMeas hGood hZ hPair ht hDiscard
  have hZMeas : Measurable (Z g) := pantsEnergyCount_measurable H _ (sub_pos.mpr ht)
    (sub_lt_self _ (mul_pos ha (sq_pos_of_pos hPos)))
  have hDom (X : G.Moduli g (n g) (fun _ => 0)) : Gd g X ≤ Z g X ∧ (Gd g X).descFactorial 2 ≤ Pair g X := by
    obtain ⟨γ,hInject,hShort,hCusp,hDis⟩ := hGood X
    exact retained_window_count_bounds T X a (c g) ha hPos ht 2 _ γ hInject hShort hCusp hDis
  have hQuad : (∫⁻ X, (Gd g X:ℝ≥0∞)^2 ∂μ g) ≤ ENNReal.ofReal B := by
    calc
      _ ≤ ∫⁻ X, (Z g X:ℝ≥0∞)+(Pair g X:ℝ≥0∞) ∂μ g := by
        apply lintegral_mono
        intro X
        have hAlg (m : ℕ) : (m:ℝ≥0∞)^2 = (m:ℝ≥0∞)+(m.descFactorial 2:ℝ≥0∞) := by
          cases m with
          | zero => norm_num
          | succ m => simp [Nat.descFactorial_succ,pow_two]; ring
        change (Gd g X:ℝ≥0∞)^2 ≤ (Z g X:ℝ≥0∞)+(Pair g X:ℝ≥0∞)
        rw [hAlg]
        exact add_le_add (by exact_mod_cast (hDom X).1) (by exact_mod_cast (hDom X).2)
      _ = (∫⁻ X, (Z g X:ℝ≥0∞) ∂μ g)+(∫⁻ X, (Pair g X:ℝ≥0∞) ∂μ g) :=
        lintegral_add_left ((measurable_of_countable (fun j:ℕ => (j:ℝ≥0∞))).comp hZMeas) _
      _ ≤ _ := by
        rw [ENNReal.ofReal_add (by linarith : 0 ≤ b+1) (by positivity : 0 ≤ b^2+1)]
        exact add_le_add hZ.le hPair.le
  have hTail : (∫⁻ X, if K < Gd g X then (Gd g X:ℝ≥0∞) else 0 ∂μ g) ≤ ENNReal.ofReal δ := by
    apply (nat_count_l1_tail_le_square (μ g) (Gd g) K).trans
    have hKpos : 0 < ((K+1:ℕ):ℝ) := by positivity
    calc
      _ ≤ ENNReal.ofReal B/((K+1:ℕ):ℝ≥0∞) := by gcongr
      _ = ENNReal.ofReal (B/((K+1:ℕ):ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos hKpos, ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_iff₀ hKpos).mpr
        have hK' := (div_lt_iff₀ hδ).mp hK
        push_cast
        nlinarith
  have hDMeas : Measurable (fun X => ((Z g X-Gd g X:ℕ):ℝ≥0∞)) :=
    (measurable_of_countable (fun j:ℕ => (j:ℝ≥0∞))).comp (hZMeas.sub hMeas)
  have hGMeas : Measurable (fun X => if K < Gd g X then (Gd g X:ℝ≥0∞) else 0) := by
    exact (measurable_of_countable (fun j:ℕ => if K < j then (j:ℝ≥0∞) else 0)).comp hMeas
  have hBudget (X : G.Moduli g (n g) (fun _ => 0)) :
      (if 2*K < Z g X then (Z g X:ℝ≥0∞) else 0) ≤
      2*((Z g X-Gd g X:ℕ):ℝ≥0∞)+2*(if K < Gd g X then (Gd g X:ℝ≥0∞) else 0) := by
    by_cases hz : 2*K < Z g X
    · rw [ite_eq_left hz]
      by_cases hg : K < Gd g X
      · rw [ite_eq_left hg]
        have hn : Z g X ≤ 2*(Z g X-Gd g X)+2*Gd g X := by omega
        exact_mod_cast hn
      · rw [ite_eq_right hg,mul_zero,add_zero]
        have hn : Z g X ≤ 2*(Z g X-Gd g X) := by omega
        exact_mod_cast hn
    · rw [ite_eq_right hz]
      exact bot_le
  calc
    _ ≤ ∫⁻ X, 2*((Z g X-Gd g X:ℕ):ℝ≥0∞)+2*(if K < Gd g X then (Gd g X:ℝ≥0∞) else 0) ∂μ g :=
      lintegral_mono hBudget
    _ = 2*(∫⁻ X, ((Z g X-Gd g X:ℕ):ℝ≥0∞) ∂μ g)+2*(∫⁻ X, if K < Gd g X then (Gd g X:ℝ≥0∞) else 0 ∂μ g) := by
      have hD : Measurable (fun X => 2*((Z g X-Gd g X:ℕ):ℝ≥0∞)) := measurable_const.mul hDMeas
      rw [lintegral_add_left hD, lintegral_const_mul _ hDMeas, lintegral_const_mul _ hGMeas]
    _ ≤ 2*ENNReal.ofReal δ+2*ENNReal.ofReal δ := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp [δ]
      ring

end WP.V5.Stage1.LiteralCutTransplant
