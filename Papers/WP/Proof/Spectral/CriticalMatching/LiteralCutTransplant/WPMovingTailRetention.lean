import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingModelTails

/-! A single closed moving upper-tail catalogue can be recovered from the
literal finite-bin good catalogues. The upper endpoint grows by a diagonal
choice, using the original K.9 first moment for the omitted short waists. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w uT
open Set Filter MeasureTheory Asymptotics WP.External
open scoped ENNReal Topology

namespace WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PantsEnergy WP.V5.Stage1.LocalizedLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof

/-- The first discarded count required by (K.19) follows from (K.12) on
finite half-open bins and the actual first moments on closed upper tails.
The retained count is measurable and is realized by disjoint actual cuffs
on the same WP surfaces. -/
theorem moving_edge_retained_closed_tail_of_bin_discards
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,uT} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a : ℝ) (ha : 0 < a)
    (hBins : ∀ b : ℝ, a < b → ∃ Good : ∀ g, G.Moduli g (n g) (fun _ => 0) → ℕ,
      (∀ᶠ g in atTop, Measurable (Good g)) ∧
      (∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
        ∃ γ : Fin (Good g X) → H.Primitive g (n g) X,
          Function.Injective γ ∧
          (∀ i, a ≤ waistProfile (H.length (γ i))/(cuspScale g (n g))^2) ∧
          (∀ i, ∃ U : Finset (Fin (n g)), H.planarSide (γ i) = some U ∧ U.card = 2) ∧
          (∀ i j, i ≠ j → T.disjoint (γ i) (γ j))) ∧
      Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        let c := cuspScale g (n g)
        (((pantsEnergyCount H X (1/4-a*c^2)-pantsEnergyCount H X (1/4-b*c^2))-Good g X:ℕ):ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    ∃ Good : ∀ g, G.Moduli g (n g) (fun _ => 0) → ℕ,
      (∀ᶠ g in atTop, Measurable (Good g)) ∧
      (∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
        ∃ γ : Fin (Good g X) → H.Primitive g (n g) X,
          Function.Injective γ ∧
          (∀ i, modelEnergy (H.length (γ i)) ≤ 1/4-a*(cuspScale g (n g))^2) ∧
          (∀ i, ∃ U : Finset (Fin (n g)), H.planarSide (γ i) = some U ∧ U.card = 2) ∧
          (∀ i j, i ≠ j → T.disjoint (γ i) (γ j))) ∧
      Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        ((pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)-Good g X:ℕ):ℝ≥0∞)
        ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  classical
  let κ := edgeIntensityConstant
  have hκ : 0 ≤ κ := by unfold κ edgeIntensityConstant; positivity
  let b (k : ℕ) := a+κ*((k:ℝ)+1)+1
  have hb (k : ℕ) : a<b k := by dsimp [b]; linarith [mul_nonneg hκ (by positivity : 0 ≤ (k:ℝ)+1)]
  let δ (k : ℕ) := ENNReal.ofReal (((k:ℝ)+1)⁻¹)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hNat : Tendsto (fun k : ℕ => ((k+1 : ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hi := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp hNat)
    simpa only [Function.comp_apply,Nat.cast_add,Nat.cast_one,ENNReal.ofReal_zero,δ] using hi
  have hSmall (k : ℕ) : ENNReal.ofReal (κ/b k) < δ k := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    rw [inv_eq_one_div,div_lt_div_iff₀ (ha.trans (hb k)) (by positivity)]
    dsimp [b]
    linarith
  choose C hCM hCG hCD using fun k : ℕ => hBins (b k) (hb k)
  let Ω g := G.Moduli g (n g) (fun _ => 0)
  let μ g := wpProbability G g (n g)
  let t (v : ℝ) (g : ℕ) := 1/4-v*(cuspScale g (n g))^2
  let Z (v : ℝ) (g : ℕ) (X : Ω g) := pantsEnergyCount H X (t v g)
  let IsRetained (g : ℕ) (N : Ω g → ℕ) := ∀ X : Ω g,
    ∃ γ : Fin (N X) → H.Primitive g (n g) X,
      Function.Injective γ ∧
      (∀ i, modelEnergy (H.length (γ i)) ≤ t a g) ∧
      (∀ i, ∃ U : Finset (Fin (n g)), H.planarSide (γ i) = some U ∧ U.card = 2) ∧
      (∀ i j, i ≠ j → T.disjoint (γ i) (γ j))
  let err (g : ℕ) (N : Ω g → ℕ) := ∫⁻ X,((Z a g X-N X:ℕ):ℝ≥0∞) ∂μ g
  let admissible (k g : ℕ) := Measurable (C k g) ∧ IsRetained g (C k g) ∧ err g (C k g) ≤ δ k
  have hAd (k : ℕ) : ∀ᶠ g in atTop, admissible k g := by
    let D (g : ℕ) (X : Ω g) := ((Z a g X-Z (b k) g X-C k g X:ℕ):ℝ≥0∞)
    have hMean := moving_edge_full_model_mean T MI n hc hPos hLog (b k) (ha.trans (hb k))
    have hSum := (hCD k).add hMean
    rw [zero_add] at hSum
    filter_upwards [hCM k,hCG k,hPos,hSum.eventually_le_const (hSmall k)] with g hM hG hp hBound
    have hMeas (v : ℝ) (hv : 0 < v) : Measurable (Z v g) :=
      pantsEnergyCount_measurable_below_quarter H (t v g) (sub_lt_self _ (mul_pos hv (sq_pos_of_pos hp)))
    have hD : Measurable (D g) :=
      (measurable_of_countable (fun N : ℕ => (N : ℝ≥0∞))).comp
        (((hMeas a ha).sub (hMeas (b k) (ha.trans (hb k)))).sub hM)
    refine ⟨hM,?_,?_⟩
    · intro X
      obtain ⟨γ,hγ,hWindow,hC,hDis⟩ := hG X
      refine ⟨γ,hγ,fun i => ?_,hC,hDis⟩
      rw [modelEnergy_eq_quarter_sub_waistProfile]
      exact sub_le_sub_left ((le_div_iff₀ (sq_pos_of_pos hp)).mp (hWindow i)) _
    · calc
        err g (C k g) ≤ ∫⁻ X, D g X + (Z (b k) g X : ℝ≥0∞) ∂μ g := by
          apply lintegral_mono
          intro X
          change ((Z a g X-C k g X:ℕ):ℝ≥0∞) ≤
            ((Z a g X-Z (b k) g X-C k g X:ℕ):ℝ≥0∞)+(Z (b k) g X:ℝ≥0∞)
          rw [← Nat.cast_add]
          exact Nat.cast_le.mpr (by omega : Z a g X-C k g X ≤ (Z a g X-Z (b k) g X-C k g X)+Z (b k) g X)
        _ = (∫⁻ X, D g X ∂μ g)+(∫⁻ X, (Z (b k) g X:ℝ≥0∞) ∂μ g) := lintegral_add_left hD _
        _ ≤ δ k := hBound
  let k (g : ℕ) := Nat.findGreatest (fun j => admissible j g) g
  have hKG : ∀ᶠ g in atTop, admissible (k g) g :=
    (hAd 0).mono fun g hg => Nat.findGreatest_spec (P:=fun j => admissible j g) (Nat.zero_le g) hg
  have hK : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [eventually_ge_atTop K,hAd K] with g hg hA
    exact Nat.le_findGreatest (P:=fun j => admissible j g) hg hA
  refine ⟨fun g => C (k g) g,hKG.mono (fun _ h => h.1),hKG.mono (fun _ h => h.2.1),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hδ.comp hK)
    (Eventually.of_forall (fun _ => bot_le)) (hKG.mono (fun _ h => h.2.2))

end WP.V5.Stage1.LiteralCutTransplant
