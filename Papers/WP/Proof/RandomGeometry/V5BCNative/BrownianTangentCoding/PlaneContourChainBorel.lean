import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneContourCosts
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourChains
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Nat.Pairing

/-! Joint Borel dependence of the original Brownian-plane distance. The
integer witness boxes exhaust all finite chains without truncating the outer
lifetime interval in a tree step. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Topology ENNReal

namespace WP.V5.Brownian.TangentCoding

abbrev MarkedPlanePaths := (NonnegativeLifetimePath × C(ℝ,ℝ)) × (ℝ × ℝ)

private def IsFSigma {A : Type*} [TopologicalSpace A] (s : Set A) : Prop :=
  ∃ F : ℕ → Set A, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

private theorem IsFSigma.ofClosed {A : Type*} [TopologicalSpace A]
    {s : Set A} (hs : IsClosed s) : IsFSigma s :=
  ⟨fun _ => s,fun _ => hs,by ext x; simp only [mem_iUnion]; exact ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩⟩

private theorem IsFSigma.inter {A : Type*} [TopologicalSpace A]
    {s t : Set A} (hs : IsFSigma s) (ht : IsFSigma t) : IsFSigma (s ∩ t) := by
  obtain ⟨F,hF,rfl⟩ := hs
  obtain ⟨G,hG,rfl⟩ := ht
  refine ⟨fun n => F n.unpair.1 ∩ G n.unpair.2,fun n => (hF _).inter (hG _),?_⟩
  ext x
  simp only [mem_inter_iff,mem_iUnion]
  constructor
  · rintro ⟨⟨j,hj⟩,⟨k,hk⟩⟩
    exact ⟨Nat.pair j k,by simpa only [Nat.unpair_pair] using And.intro hj hk⟩
  · rintro ⟨n,h1,h2⟩
    exact ⟨⟨_,h1⟩,⟨_,h2⟩⟩

private theorem IsFSigma.preimage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s : Set B} {f : A → B} (hs : IsFSigma s) (hf : Continuous f) : IsFSigma (f ⁻¹' s) := by
  obtain ⟨F,hF,rfl⟩ := hs
  exact ⟨fun n => f ⁻¹' F n, fun n => (hF n).preimage hf, by rw [preimage_iUnion]⟩

private theorem IsFSigma.closedMap_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {s : Set A} {f : A → B} (hs : IsFSigma s) (hf : IsClosedMap f) : IsFSigma (f '' s) := by
  obtain ⟨F,hF,rfl⟩ := hs
  exact ⟨fun n => f '' F n, fun n => hf _ (hF n), by rw [image_iUnion]⟩

private theorem IsFSigma.measurableSet {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] {s : Set A} (hs : IsFSigma s) : MeasurableSet s := by
  obtain ⟨F,hF,rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hF n).measurableSet

private abbrev PlaneWitness (n : ℕ) (q : FiniteContourChainShape) :=
  FiniteContourChainWitness (2 * (n : ℝ)) q

private def originalMidpoint (n : ℕ) (m : ContourTime (2 * (n : ℝ))) : ℝ := m.val - n

private theorem continuous_originalMidpoint (n : ℕ) : Continuous (originalMidpoint n) :=
  continuous_subtype_val.sub continuous_const

private def planeValid (n : ℕ) (X : C(ℝ,ℝ)) :
    (q : FiniteContourChainShape) → ℝ → ℝ → PlaneWitness n q → Prop
  | .point, s, t, _ => s = t
  | .tree, s, t, _ => planeTreeSame X s t
  | .label, _, _, _ => True
  | .concat l r, s, t, w =>
    planeValid n X l s (originalMidpoint n w.1) w.2.1 ∧
      planeValid n X r (originalMidpoint n w.1) t w.2.2
  | .reverse l, s, t, w => planeValid n X l t s w

private def planeWeight (n : ℕ) (z : C(ℝ,ℝ)) :
    (q : FiniteContourChainShape) → ℝ → ℝ → PlaneWitness n q → ℝ
  | .point, _, _, _ | .tree, _, _, _ => 0
  | .label, s, t, _ => intervalLabelCost z s t
  | .concat l r, s, t, w =>
    planeWeight n z l s (originalMidpoint n w.1) w.2.1 +
      planeWeight n z r (originalMidpoint n w.1) t w.2.2
  | .reverse l, s, t, w => planeWeight n z l t s w

private theorem planeWeight_nonneg (n : ℕ) (z : C(ℝ,ℝ)) (q : FiniteContourChainShape)
    (s t : ℝ) (w : PlaneWitness n q) : 0 ≤ planeWeight n z q s t w := by
  induction q generalizing s t with
  | point | tree => exact le_rfl
  | label => exact intervalLabelCost_nonneg z z.continuous s t
  | concat _ _ hl hr => exact add_nonneg (hl s _ w.2.1) (hr _ t w.2.2)
  | reverse _ hi => exact hi t s w

private theorem planeChain_of_valid (n : ℕ) (X z : C(ℝ,ℝ)) (q : FiniteContourChainShape)
    (s t : ℝ) (w : PlaneWitness n q) (hw : planeValid n X q s t w) :
    CodeChain (planeTreeSame X) (planeCost z) s t
      (ENNReal.ofReal (planeWeight n z q s t w)) := by
  induction q generalizing s t with
  | point =>
    change s = t at hw
    subst t
    simpa only [planeWeight, ENNReal.ofReal_zero] using
      (CodeChain.nil s : CodeChain (planeTreeSame X) (planeCost z) s s 0)
  | tree =>
    simpa only [planeWeight, ENNReal.ofReal_zero] using
      (CodeChain.sameTreePoint hw : CodeChain (planeTreeSame X) (planeCost z) s t 0)
  | label => exact CodeChain.labelLeg s t
  | concat l r hl hr =>
    obtain ⟨h₁,h₂⟩ := hw
    rw [planeWeight, ENNReal.ofReal_add
      (planeWeight_nonneg n z l s _ w.2.1) (planeWeight_nonneg n z r _ t w.2.2)]
    exact CodeChain.concat (hl s _ w.2.1 h₁) (hr _ t w.2.2 h₂)
  | reverse _ hi => exact CodeChain.reverse (hi t s w hw)

private theorem valid_of_planeChain (X z : C(ℝ,ℝ)) {s t : ℝ} {d : ℝ≥0∞}
    (h : CodeChain (planeTreeSame X) (planeCost z) s t d) :
    ∃ (q : FiniteContourChainShape) (k : ℕ), ∀ n ≥ k, ∃ w : PlaneWitness n q,
      planeValid n X q s t w ∧ d = ENNReal.ofReal (planeWeight n z q s t w) := by
  induction h with
  | nil x => exact ⟨.point,0,fun _ _ => ⟨(),rfl,ENNReal.ofReal_zero.symm⟩⟩
  | sameTreePoint h => exact ⟨.tree,0,fun _ _ => ⟨(),h,ENNReal.ofReal_zero.symm⟩⟩
  | labelLeg x y => exact ⟨.label,0,fun _ _ => ⟨(),trivial,rfl⟩⟩
  | @concat x y t d₁ d₂ _ _ h₁ h₂ =>
    obtain ⟨l,k₁,hL⟩ := h₁
    obtain ⟨r,k₂,hR⟩ := h₂
    obtain ⟨k₃,hk₃⟩ := exists_nat_gt |y|
    refine ⟨.concat l r,max (max k₁ k₂) k₃,fun n hn => ?_⟩
    obtain ⟨u,hU,hDu⟩ := hL n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    obtain ⟨v,hV,hDv⟩ := hR n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    have hy := hk₃.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn) : (k₃:ℝ) ≤ n)
    let m : ContourTime (2 * (n : ℝ)) := ⟨y+n,by
      obtain ⟨hLow,hHigh⟩ := abs_le.mp hy
      exact ⟨by linarith only [hLow],by linarith only [hHigh]⟩⟩
    have hm : originalMidpoint n m = y := by
      change y + n - n = y
      ring
    refine ⟨(m,u,v),?_⟩
    simp only [planeValid,planeWeight,hm]
    rw [hDu,hDv,ENNReal.ofReal_add (planeWeight_nonneg n z l x y u)
      (planeWeight_nonneg n z r y t v)]
    exact ⟨⟨hU,hV⟩,rfl⟩
  | reverse _ h =>
    obtain ⟨q,k,hq⟩ := h
    exact ⟨.reverse q,k,hq⟩

private def leftInput (n : ℕ) (l r : FiniteContourChainShape) :
    MarkedPlanePaths × PlaneWitness n (.concat l r) → MarkedPlanePaths × PlaneWitness n l :=
  fun p => ((p.1.1,p.1.2.1,originalMidpoint n p.2.1),p.2.2.1)

private def rightInput (n : ℕ) (l r : FiniteContourChainShape) :
    MarkedPlanePaths × PlaneWitness n (.concat l r) → MarkedPlanePaths × PlaneWitness n r :=
  fun p => ((p.1.1,originalMidpoint n p.2.1,p.1.2.2),p.2.2.2)

private def reverseInput (n : ℕ) (q : FiniteContourChainShape) :
    MarkedPlanePaths × PlaneWitness n (.reverse q) → MarkedPlanePaths × PlaneWitness n q :=
  fun p => ((p.1.1,p.1.2.2,p.1.2.1),p.2)

private theorem continuous_leftInput (n : ℕ) (l r : FiniteContourChainShape) :
    Continuous (leftInput n l r) := by
  unfold leftInput
  change Continuous (fun p : MarkedPlanePaths × (ContourTime (2 * (n:ℝ)) ×
      PlaneWitness n l × PlaneWitness n r) =>
    (((p.1.1,p.1.2.1,originalMidpoint n p.2.1),p.2.2.1) : MarkedPlanePaths × PlaneWitness n l))
  exact ((continuous_fst.fst).prodMk (continuous_fst.snd.fst.prodMk
    ((continuous_originalMidpoint n).comp continuous_snd.fst))).prodMk continuous_snd.snd.fst

private theorem continuous_rightInput (n : ℕ) (l r : FiniteContourChainShape) :
    Continuous (rightInput n l r) := by
  unfold rightInput
  change Continuous (fun p : MarkedPlanePaths × (ContourTime (2 * (n:ℝ)) ×
      PlaneWitness n l × PlaneWitness n r) =>
    (((p.1.1,originalMidpoint n p.2.1,p.1.2.2),p.2.2.2) : MarkedPlanePaths × PlaneWitness n r))
  exact ((continuous_fst.fst).prodMk (((continuous_originalMidpoint n).comp continuous_snd.fst).prodMk
    continuous_fst.snd.snd)).prodMk continuous_snd.snd.snd

private theorem continuous_reverseInput (n : ℕ) (q : FiniteContourChainShape) :
    Continuous (reverseInput n q) := by
  unfold reverseInput
  change Continuous (fun p : MarkedPlanePaths × PlaneWitness n q => ((p.1.1,p.1.2.2,p.1.2.1),p.2))
  fun_prop

private theorem isFSigma_planeValid (n : ℕ) (q : FiniteContourChainShape) :
    IsFSigma {p : MarkedPlanePaths × PlaneWitness n q |
      planeValid n p.1.1.1.val q p.1.2.1 p.1.2.2 p.2} := by
  induction q with
  | point =>
    change IsFSigma {p : MarkedPlanePaths × Unit | p.1.2.1 = p.1.2.2}
    exact .ofClosed (isClosed_eq (by fun_prop) (by fun_prop))
  | tree =>
    have h : Continuous (fun p : MarkedPlanePaths × Unit => (p.1.1.1,p.1.2.1,p.1.2.2)) := by fun_prop
    exact (show IsFSigma _ from planeTreeSame_eq_union_closed).preimage h
  | label =>
    change IsFSigma (univ : Set (MarkedPlanePaths × Unit))
    exact .ofClosed isClosed_univ
  | concat l r hL hR =>
    exact (hL.preimage (continuous_leftInput n l r)).inter (hR.preimage (continuous_rightInput n l r))
  | reverse q h => exact h.preimage (continuous_reverseInput n q)

private theorem continuous_planeWeight (n : ℕ) (q : FiniteContourChainShape) :
    Continuous (fun p : MarkedPlanePaths × PlaneWitness n q =>
      planeWeight n p.1.1.2 q p.1.2.1 p.1.2.2 p.2) := by
  induction q with
  | point | tree => exact continuous_const
  | label =>
    have h : Continuous (fun p : MarkedPlanePaths × Unit => (p.1.1.2,p.1.2.1,p.1.2.2)) := by fun_prop
    exact continuous_intervalLabelCost.comp h
  | concat l r hL hR =>
    exact (hL.comp (continuous_leftInput n l r)).add (hR.comp (continuous_rightInput n l r))
  | reverse q h => exact h.comp (continuous_reverseInput n q)

private theorem measurable_plane_chain_sublevel (n : ℕ) (q : FiniteContourChainShape) (a : ℝ) :
    MeasurableSet {p : MarkedPlanePaths | ∃ w : PlaneWitness n q,
      planeValid n p.1.1.val q p.2.1 p.2.2 w ∧
      planeWeight n p.1.2 q p.2.1 p.2.2 w ≤ a} := by
  let S := {p : MarkedPlanePaths × PlaneWitness n q |
    planeValid n p.1.1.1.val q p.1.2.1 p.1.2.2 p.2 ∧
    planeWeight n p.1.1.2 q p.1.2.1 p.1.2.2 p.2 ≤ a}
  have hs : IsFSigma S := (isFSigma_planeValid n q).inter
    (.ofClosed (isClosed_le (continuous_planeWeight n q) continuous_const))
  have he : {p : MarkedPlanePaths | ∃ w : PlaneWitness n q,
      planeValid n p.1.1.val q p.2.1 p.2.2 w ∧
      planeWeight n p.1.2 q p.2.1 p.2.2 w ≤ a} = Prod.fst '' S := by
    ext p
    constructor
    · rintro ⟨w,h⟩
      exact ⟨(p,w),h,rfl⟩
    · rintro ⟨⟨p,w⟩,h,rfl⟩
      exact ⟨w,h⟩
  rw [he]
  exact (hs.closedMap_image isClosedMap_fst_of_compactSpace).measurableSet

private theorem plane_chain_lt_iff (p : MarkedPlanePaths) (a : ℝ≥0∞) :
    chainEDistance (planeTreeSame p.1.1.val) (planeCost p.1.2) p.2.1 p.2.2 < a ↔
    ∃ (q : FiniteContourChainShape) (n : ℕ) (b : ℚ), ENNReal.ofReal (b : ℝ) < a ∧
      ∃ w : PlaneWitness n q, planeValid n p.1.1.val q p.2.1 p.2.2 w ∧
        planeWeight n p.1.2 q p.2.1 p.2.2 w ≤ b := by
  constructor
  · intro h
    rw [chainEDistance,iInf_lt_iff] at h
    obtain ⟨d,hd⟩ := h
    rw [iInf_lt_iff] at hd
    obtain ⟨hChain,hlt⟩ := hd
    obtain ⟨q,n,hn⟩ := valid_of_planeChain p.1.1.val p.1.2 hChain
    obtain ⟨w,hValid,hCost⟩ := hn n le_rfl
    let v := planeWeight n p.1.2 q p.2.1 p.2.2 w
    have hv : 0 ≤ v := planeWeight_nonneg n p.1.2 q p.2.1 p.2.2 w
    by_cases ha : a = ⊤
    · obtain ⟨b,hb⟩ := exists_rat_gt v
      exact ⟨q,n,b,ha.symm ▸ ENNReal.ofReal_lt_top,w,hValid,hb.le⟩
    · rw [hCost] at hlt
      have hV := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ha).mpr hlt
      rw [ENNReal.toReal_ofReal hv] at hV
      obtain ⟨b,hb,hba⟩ := exists_rat_btwn hV
      have hlt' : ENNReal.ofReal (b : ℝ) < a := by
        apply (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ha).mp
        rwa [ENNReal.toReal_ofReal (hv.trans hb.le)]
      exact ⟨q,n,b,hlt',w,hValid,hb.le⟩
  · rintro ⟨q,n,b,hba,w,hw,hCost⟩
    have h := chainEDistance_le _ _ (planeChain_of_valid n p.1.1.val p.1.2 q p.2.1 p.2.2 w hw)
    exact (h.trans (ENNReal.ofReal_le_ofReal hCost)).trans_lt hba

/-- The original Brownian-plane chain metric is jointly measurable in both
paths and both marked times on the nonnegative lifetime paths. The full
unbounded exterior intervals occur in every crossing-zero tree step. -/
theorem measurable_marked_plane_chainEDistance :
    Measurable (fun p : MarkedPlanePaths =>
      chainEDistance (planeTreeSame p.1.1.val) (planeCost p.1.2) p.2.1 p.2.2) := by
  apply measurable_of_Iio
  intro a
  let S (q : FiniteContourChainShape) (n : ℕ) (b : ℚ) := {p : MarkedPlanePaths |
    ∃ w : PlaneWitness n q, planeValid n p.1.1.val q p.2.1 p.2.2 w ∧
      planeWeight n p.1.2 q p.2.1 p.2.2 w ≤ b}
  have he : (fun p : MarkedPlanePaths =>
      chainEDistance (planeTreeSame p.1.1.val) (planeCost p.1.2) p.2.1 p.2.2) ⁻¹' Iio a =
      ⋃ (q : FiniteContourChainShape) (n : ℕ) (b : ℚ) (_h : ENNReal.ofReal (b : ℝ) < a), S q n b := by
    ext p
    simp only [mem_preimage,mem_Iio,mem_iUnion,S,mem_ofPred_eq,exists_prop]
    exact plane_chain_lt_iff p a
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => measurable_plane_chain_sublevel n q b

theorem measurable_marked_plane_distance :
    Measurable (fun p : MarkedPlanePaths =>
      @dist (PlaneCodeSpace p.1.1.val p.1.2)
        (instMetricSpaceCodeQuotient (planeTreeSame p.1.1.val) (planeCost p.1.2)
          (fun _ _ => ENNReal.ofReal_ne_top)).toDist
        (planeCodeProjection p.1.1.val p.1.2 p.2.1) (planeCodeProjection p.1.1.val p.1.2 p.2.2)) :=
  ENNReal.measurable_toReal.comp measurable_marked_plane_chainEDistance

end WP.V5.Brownian.TangentCoding
