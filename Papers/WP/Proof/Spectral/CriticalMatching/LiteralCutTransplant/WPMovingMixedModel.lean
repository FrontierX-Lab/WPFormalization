import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingIntervalCounts
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeTailMoments
import Papers.WP.Proof.Critical.PantsEnergy.Process
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.EnergyCount
import Papers.WP.Proof.Probability.FactorialMomentsPositive
import Papers.WP.Proof.Probability.LawConvergenceBadEvent
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Data.Fintype.CardEmbedding

/-! Mixed physical moving bin counts from the same original ordered
Campbell tuples. Only actual retained-cut losses are supplied separately. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.External WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.PantsEnergy WP.V5.Critical.DisjointPants
open scoped ENNReal NNReal _root_.Topology

/-- Ordered Campbell slots grouped by their physical deficit windows. -/
def movingBinSlot {d : ℕ} (α : Fin d → ℕ) :
    Fin (Fintype.card (Σ i : Fin d,Fin (α i))) ≃ (Σ i : Fin d,Fin (α i)) :=
  (Fintype.equivFin _).symm

private theorem moving_bin_tuple_count_bounds {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,uT} G H)
    {g n d : ℕ} (X : G.Moduli g n (fun _=>0)) (c a₀ : ℝ) (hc : 0 < c) (ha₀ : 0 < a₀)
    (a b : Fin d → ℝ) (ha : ∀ i, a₀ ≤ a i) (hab : ∀ i, a i < b i)
    (ht : ∀ i, b i*c^2 < 1/4) (ht₀ : a₀*c^2 < 1/4)
    (m α : Fin d → ℕ) (γ : (Σ i : Fin d,Fin (m i)) → H.Primitive g n X) (hγ : Function.Injective γ)
    (hWindow : ∀ p : Σ i : Fin d,Fin (m i),
      a p.1 ≤ waistProfile (H.length (γ p))/c^2 ∧ waistProfile (H.length (γ p))/c^2 < b p.1)
    (hCusp : ∀ p, ∃ U : Finset (Fin n), H.planarSide (γ p) = some U ∧ U.card = 2)
    (hDis : ∀ p q, p ≠ q → T.disjoint (γ p) (γ q)) :
    (∀ i, m i ≤ pantsEnergyCount H X (1/4-a i*c^2)-pantsEnergyCount H X (1/4-b i*c^2)) ∧
      (∏ i,(m i).descFactorial (α i)) ≤
        windowCount T X (edgeWaistCutoff a₀ c) (fun j =>
          let i := (movingBinSlot α j).1
          Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c)) := by
  classical
  let L := edgeWaistCutoff a₀ c
  let I (i : Fin d) := Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c)
  have hI (p : Σ i : Fin d,Fin (m i)) : H.length (γ p) ∈ I p.1 := by
    dsimp only [I]
    rw [← moving_edge_model_interval_Ioc _ _ c (ha₀.trans_le (ha p.1)) (hab p.1) hc (ht p.1)]
    exact ⟨(H.length_pos _).le,hWindow p⟩
  have hL (p : Σ i : Fin d,Fin (m i)) : H.length (γ p) ≤ L := by
    have h : H.length (γ p) ∈ Icc 0 (edgeWaistCutoff a₀ c) := by
      rw [← moving_edge_model_superlevel_Icc a₀ c ha₀ hc ht₀]
      exact ⟨(H.length_pos _).le,(ha p.1).trans (hWindow p).1⟩
    exact h.2
  constructor
  · intro i
    let f (j : Fin (m i)) : {p : OrderedTuple T (r:=1) X L // ∀ l,H.length (p.val.val l) ∈ I i} :=
      ⟨⟨⟨fun _ => γ ⟨i,j⟩,fun _ _ _ => Subsingleton.elim _ _,
        fun _ => (H.mem_shortPlanar X 2 L _).mpr ⟨hL ⟨i,j⟩,hCusp ⟨i,j⟩⟩⟩,
        fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩,fun _ => hI ⟨i,j⟩⟩
    have hInj : Function.Injective f := by
      intro j k h
      have he := hγ (congrArg (fun p => p.val.val.val 0) h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have hh := Nat.card_le_card_of_injective f hInj
    rw [Nat.card_fin] at hh
    change m i ≤ windowCount T X L (fun _ : Fin 1 => I i) at hh
    rwa [moving_edge_one_interval_eq_model_count_difference T X a₀ (a i) (b i) c ha₀ (ha i) (hab i) hc (ht i)] at hh
  · let e := movingBinSlot α
    let D := (i : Fin d) → Fin (α i) ↪ Fin (m i)
    let slot (f : D) (j : Fin (Fintype.card (Σ i : Fin d,Fin (α i)))) : Σ i : Fin d,Fin (m i) :=
      ⟨(e j).1,f (e j).1 (e j).2⟩
    have hSlot (f : D) : Function.Injective (slot f) := by
      intro j l h
      apply e.injective
      have hg (p q : Σ i : Fin d,Fin (α i)) :
          (⟨p.1,f p.1 p.2⟩ : Σ i : Fin d,Fin (m i)) = ⟨q.1,f q.1 q.2⟩ → p=q := by
        rcases p with ⟨i,k⟩
        rcases q with ⟨j,k'⟩
        intro he
        have hi : i=j := congrArg Sigma.fst he
        subst j
        congr 1
        exact (f i).injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
      exact hg _ _ h
    let f (k : D) : {p : OrderedTuple T X L // ∀ j,H.length (p.val.val j) ∈ I ((e j).1)} :=
      ⟨⟨⟨γ ∘ slot k,hγ.comp (hSlot k),fun j => (H.mem_shortPlanar X 2 L _).mpr
        ⟨hL (slot k j),hCusp (slot k j)⟩⟩,
        fun _ _ h => hDis _ _ (fun he => h (hSlot k he))⟩,fun j => hI (slot k j)⟩
    have hInj : Function.Injective f := by
      intro k l h
      funext i
      apply Function.Embedding.ext
      intro j
      have hh := hγ (congrArg (fun p => p.val.val.val (e.symm ⟨i,j⟩)) h)
      change slot k (e.symm ⟨i,j⟩) = slot l (e.symm ⟨i,j⟩) at hh
      have he : e (e.symm ⟨i,j⟩) = ⟨i,j⟩ := e.apply_symm_apply _
      have hv := congrArg (fun p : Σ i : Fin d,Fin (m i) => p.2.val) hh
      change (k (e (e.symm ⟨i,j⟩)).1 (e (e.symm ⟨i,j⟩)).2).val =
        (l (e (e.symm ⟨i,j⟩)).1 (e (e.symm ⟨i,j⟩)).2).val at hv
      rw [he] at hv
      exact Fin.ext hv
    have hh := Nat.card_le_card_of_injective f hInj
    rw [Nat.card_eq_fintype_card,Fintype.card_pi] at hh
    simpa only [D,Fintype.card_embedding_eq,Fintype.card_fin,windowCount,L,I,e] using hh

/-- The joint law of the actual moving model bin counts, under the original
geometric loss estimates for retained disjoint tuples. The disjoint-tuple
moment itself is derived from (K.9) with the physical half-open windows. -/
theorem wp_moving_model_mixed_poisson_of_retained_tuple_loss
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,uT} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (d : ℕ) (a₀ : ℝ) (ha₀ : 0 < a₀) (a b : Fin d → ℝ) (ha : ∀ i, a₀ ≤ a i) (hab : ∀ i, a i < b i)
    (Gd : ∀ g, G.Moduli g (n g) (fun _ => 0) → Fin d → ℕ)
    (hMeas : ∀ᶠ g in atTop, Measurable (Gd g))
    (hGeom : ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
      ∃ γ : (Σ i : Fin d,Fin (Gd g X i)) → H.Primitive g (n g) X,
        Function.Injective γ ∧
        (∀ p : Σ i : Fin d,Fin (Gd g X i),
          a p.1 ≤ waistProfile (H.length (γ p))/(cuspScale g (n g))^2 ∧
            waistProfile (H.length (γ p))/(cuspScale g (n g))^2 < b p.1) ∧
        (∀ p, ∃ U : Finset (Fin (n g)), H.planarSide (γ p) = some U ∧ U.card = 2) ∧
        (∀ p q, p ≠ q → T.disjoint (γ p) (γ q)))
    (hDiscard : ∀ i, Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
        let c := cuspScale g (n g)
        (((pantsEnergyCount H X (1/4-a i*c^2)-pantsEnergyCount H X (1/4-b i*c^2))-Gd g X i:ℕ):ENNReal)
        ∂wpProbability G g (n g)) atTop (𝓝 0))
    (hLoss : ∀ α : Fin d → ℕ, Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      let c := cuspScale g (n g)
      ((windowCount T X (edgeWaistCutoff a₀ c) (fun j =>
        let i := (movingBinSlot α j).1
        Ioc (edgeWaistCutoff (b i) c) (edgeWaistCutoff (a i) c))-
        ∏ i,(Gd g X i).descFactorial (α i):ℕ):ENNReal) ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X i => let c := cuspScale g (n g)
        pantsEnergyCount H X (1/4-a i*c^2)-pantsEnergyCount H X (1/4-b i*c^2))
      (productPoissonMeasure (fun i => Real.toNNReal (edgeIntensityConstant/a i-edgeIntensityConstant/b i))) id := by
  classical
  let μ g := wpProbability G g (n g)
  let c g := cuspScale g (n g)
  let t (a : ℝ) (g : ℕ) := 1/4-a*c g^2
  let Ω (g : ℕ) := G.Moduli g (n g) (fun _=>0)
  let Z (g : ℕ) (X : Ω g) (i : Fin d) := pantsEnergyCount H X (t (a i) g)-pantsEnergyCount H X (t (b i) g)
  let q (i : Fin d) := edgeIntensityConstant/a i-edgeIntensityConstant/b i
  let rate (i : Fin d) := Real.toNNReal (q i)
  have ha' (i : Fin d) : 0 < a i := ha₀.trans_le (ha i)
  have hb' (i : Fin d) : 0 < b i := (ha' i).trans (hab i)
  have hκ : 0 ≤ edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  have hq (i : Fin d) : 0 ≤ q i := sub_nonneg.mpr (div_le_div_of_nonneg_left hκ (ha' i) (hab i).le)
  let D (α : Fin d → ℕ) (g : ℕ) (X : Ω g) := windowCount T X (edgeWaistCutoff a₀ (c g))
    (fun j => let i := (movingBinSlot α j).1
      Ioc (edgeWaistCutoff (b i) (c g)) (edgeWaistCutoff (a i) (c g)))
  let F (α : Fin d → ℕ) (g : ℕ) (X : Ω g) := ∏ i,(Gd g X i).descFactorial (α i)
  have ht (v : ℝ) : ∀ᶠ g in atTop, v*c g^2 < 1/4 := by
    have h := (hc.pow 2).const_mul v
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hAll : ∀ᶠ g in atTop, ∀ i, b i*c g^2 < 1/4 := Filter.eventually_all.mpr (fun i => ht (b i))
  have hDom (α : Fin d → ℕ) : ∀ᶠ g in atTop, ∀ X,
      (∀ i,Gd g X i ≤ Z g X i) ∧ F α g X ≤ D α g X := by
    filter_upwards [hPos,ht a₀,hAll,hGeom] with g hg ht₀ hB hGeom X
    obtain ⟨γ,hγ,hBounds,hCusp,hDis⟩ := hGeom X
    exact moving_bin_tuple_count_bounds T X (c g) a₀ hg ha₀ a b ha hab hB ht₀ _ α γ hγ hBounds hCusp hDis
  have hp : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g) :=
    (eventually_ge_atTop (2:ℕ)).mono fun g hg => probability_all_cusps G g (n g) hg
  have hZ : ∀ᶠ g in atTop, Measurable (Z g) := by
    filter_upwards [hPos] with g hg
    have hMeasCount (v : ℝ) (hv : 0 < v) : Measurable (fun X : Ω g => pantsEnergyCount H X (t v g)) :=
      pantsEnergyCount_measurable_below_quarter H (t v g) (sub_lt_self _ (mul_pos hv (sq_pos_of_pos hg)))
    exact Measurable.of_eval (fun i => (hMeasCount (a i) (ha' i)).sub (hMeasCount (b i) (hb' i)))
  have hMom : MixedFactorialMomentLimit μ Gd rate := by
    intro α
    let e := movingBinSlot α
    let r := Fintype.card (Σ i : Fin d,Fin (α i))
    have hFull := moving_edge_ordered_disjoint_interval_moments T MI n hc hPos hLog r a₀ ha₀
      (fun j => a (e j).1) (fun j => b (e j).1) (fun j => ha _) (fun j => hab _)
    have heProduct : (∏ j : Fin r,q (e j).1) = ∏ i,q i ^ (α i) := by
      rw [e.prod_comp (fun p => q p.1),Fintype.prod_sigma]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    change Tendsto (fun g => ∫⁻ X, (D α g X:ENNReal) ∂μ g) atTop
      (𝓝 (ENNReal.ofReal (∏ j : Fin r,q (e j).1))) at hFull
    rw [heProduct,ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg (hq i) _)] at hFull
    simp_rw [ENNReal.ofReal_pow (hq _)] at hFull
    have hLo := ENNReal.Tendsto.sub hFull (hLoss α) (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at hLo
    simp_rw [← Nat.cast_prod]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hFull
    · filter_upwards [hMeas] with g hmg
      have hmF : Measurable (fun X => (F α g X:ENNReal)) :=
        (measurable_of_countable (fun k : Fin d → ℕ => ((∏ i,(k i).descFactorial (α i) : ℕ):ENNReal))).comp hmg
      have h := lintegral_sub_le (fun X => (F α g X:ENNReal)) (fun X => (D α g X:ENNReal)) hmF (μ:=μ g)
      simp only [← ENNReal.natCast_sub] at h
      exact tsub_le_iff_right.mpr (by simpa only [add_comm] using tsub_le_iff_right.mp h)
    · filter_upwards [hDom α] with g hg
      exact lintegral_mono (fun X => Nat.cast_le.mpr (hg X).2)
  have hGoodLaw := factorial_moments_poisson_from_mixed_moments μ Gd hp
    (hMeas.mono fun _ h => h.aemeasurable) rate hMom
  let E (g : ℕ) (i : Fin d) := {X | Z g X i ≠ Gd g X i}
  have hSingle (i : Fin d) : Tendsto (fun g => (μ g).real (E g i)) atTop (𝓝 0) := by
    have hL := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hDiscard i)
    rw [ENNReal.toReal_zero] at hL
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hL
    have hFin := (hDiscard i).eventually (gt_mem_nhds (show (0:ENNReal)<⊤ from ENNReal.zero_lt_top))
    filter_upwards [hZ,hMeas,hDom (fun _ => 0),hFin] with g hZg hGg hD hFin
    have hm : MeasurableSet (E g i) := (measurableSet_eq_fun
      ((measurable_pi_apply i).comp hZg) ((measurable_pi_apply i).comp hGg)).compl
    have hLe : μ g (E g i) ≤ ∫⁻ X, ((Z g X i-Gd g X i:ℕ):ENNReal) ∂μ g := by
      rw [← lintegral_indicator_one hm]
      apply lintegral_mono
      intro X
      by_cases hX : X ∈ E g i
      · rw [Set.indicator_of_mem hX]
        have ht : Gd g X i < Z g X i := lt_of_le_of_ne ((hD X).1 i) (Ne.symm hX)
        simp only [Pi.one_apply]
        simpa only [Nat.cast_one] using (Nat.cast_le (α := ENNReal)).mpr
          (by omega : 1 ≤ Z g X i-Gd g X i)
      · rw [Set.indicator_of_notMem hX]
        exact bot_le
    exact ENNReal.toReal_mono hFin.ne hLe
  let Bad (g : ℕ) : Set (Ω g) := {X | Z g X ≠ Gd g X}
  have hBad : Tendsto (fun g => (μ g).real (Bad g)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => hSingle i)
    simp only [Finset.sum_const_zero] at h
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
    filter_upwards [hp] with g hg
    let := hg
    have hSub : Bad g ⊆ ⋃ i,E g i := by
      intro X hX
      by_contra hn
      apply hX
      funext i
      exact not_not.mp (fun hi => hn (mem_iUnion.mpr ⟨i,hi⟩))
    exact (measureReal_mono (μ:=μ g) hSub).trans (measureReal_iUnion_fintype_le _)
  exact lawConverges_of_eq_off_bad_events μ Z Gd (productPoissonMeasure rate) id hp
    (hZ.mono fun _ h => h.aemeasurable) (hMeas.mono fun _ h => h.aemeasurable) Bad
    ((hZ.and hMeas).mono fun _ h => (measurableSet_eq_fun h.1 h.2).compl)
    (Eventually.of_forall fun _ _ h => not_not.mp h) hBad hGoodLaw

end WP.V5.Stage1.LiteralCutTransplant
