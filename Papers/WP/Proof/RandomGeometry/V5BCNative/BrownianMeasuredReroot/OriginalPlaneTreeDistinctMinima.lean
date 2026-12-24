import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeRootedExcursionLaw
import Batteries.Tactic.OpenPrivate

/-! In a normalized excursion there cannot be two distinct interior times
minimizing the same open interval. Use all rational rotations of the genuine
bridge before selecting its random root. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory WP.V5.Brownian.BC.OrdinaryOffspring WP.V5.Brownian.BC
open WP.Probability.Wiener WP.V5.Brownian.TangentCoding
open scoped unitInterval NNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open private actual_centerZero_map from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualArityBridgeCyclicInvariance

private abbrev Path := C(I, ℝ)
private abbrev Circle := AddCircle (1 : ℝ)
private abbrev Law := (actualMarkedBridgeWienerLaw 0 : Measure Path)
private abbrev Rotation := actualArityBridgeCircularRotation

def InnerUnique (x : Path) : Prop :=
  ∀ s u v t : I, s < u → u < v → v < t → x u = x v →
    (∀ w ∈ Ioo s t, x u ≤ x w) → False

private abbrev Y := I × I × I × I

private def opposed (δ : ℝ) (p : Path × Y) : Prop :=
  (p.2.1 : ℝ) + δ ≤ p.2.2.1 ∧ (p.2.2.1 : ℝ) + δ ≤ p.2.2.2.1 ∧
  (p.2.2.2.1 : ℝ) + δ ≤ p.2.2.2.2 ∧ p.1 p.2.2.1 = p.1 p.2.2.2.1 ∧
    ∀ w ∈ Ioo p.2.1 p.2.2.2.2, p.1 p.2.2.1 ≤ p.1 w

private theorem opposed_closed (δ : ℝ) : IsClosed {p : Path × Y | opposed δ p} := by
  simp only [opposed, ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  rw [ofPred_forall]
  refine isClosed_iInter fun w => ?_
  have ho : IsOpen {p : Path × Y | w ∈ Ioo p.2.1 p.2.2.2.2} := by
    simp only [mem_Ioo, ofPred_and]
    apply IsOpen.inter
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · exact isOpen_lt (by fun_prop) (by fun_prop)
  have hc : IsClosed {p : Path × Y | p.1 p.2.2.1 ≤ p.1 w} :=
    isClosed_le (by fun_prop) (by fun_prop)
  simp only [imp_iff_not_or]
  exact ho.isClosed_compl.union hc

theorem measurableSet_innerUnique : MeasurableSet {x | InnerUnique x} := by
  let A (q : ℚ) := Prod.fst '' {p : Path × Y | opposed q p}
  have h : {x | InnerUnique x} = (⋃ q : ℚ, ⋃ _ : 0 < q, A q)ᶜ := by
    ext x
    constructor
    · intro hx hbad
      obtain ⟨q, hq⟩ := mem_iUnion.mp hbad
      obtain ⟨hp, ⟨y, s, u, v, t⟩, ⟨h₁, h₂, h₃, he, hw⟩, rfl⟩ := mem_iUnion.mp hq
      have hq' : 0 < (q : ℝ) := by exact_mod_cast hp
      dsimp only at h₁ h₂ h₃
      exact hx s u v t ((lt_add_of_pos_right _ hq').trans_le h₁)
        ((lt_add_of_pos_right _ hq').trans_le h₂) ((lt_add_of_pos_right _ hq').trans_le h₃)
        he hw
    · intro hx s u v t hu hv ht he hw
      have h : 0 < min ((u : ℝ) - s) (min ((v : ℝ) - u) ((t : ℝ) - v)) :=
        lt_min (sub_pos.mpr hu) (lt_min (sub_pos.mpr hv) (sub_pos.mpr ht))
      obtain ⟨q, hp, hq⟩ := exists_rat_btwn h
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hq
      obtain ⟨h₂, h₃⟩ := lt_min_iff.mp h₂
      apply hx
      refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨by exact_mod_cast hp, ?_⟩⟩
      exact ⟨(x, s, u, v, t), ⟨(lt_sub_iff_add_lt'.mp h₁).le,
        (lt_sub_iff_add_lt'.mp h₂).le, (lt_sub_iff_add_lt'.mp h₃).le, he, hw⟩, rfl⟩
  rw [h]
  exact (MeasurableSet.iUnion fun q : ℚ => MeasurableSet.iUnion fun _ : 0 < q =>
    (isClosedMap_fst_of_compactSpace _ (opposed_closed q)).measurableSet).compl

private theorem anchor_ne (b c d : I) (hbc : b < c) (hcd : c ≤ d) (hd : (d : ℝ) < 1) :
    ∀ᵐ x ∂Law, ∀ u v : I, u ≤ b → c ≤ v → v ≤ d → x u = x v →
      (∀ w ≤ d, x u ≤ x w) → False := by
  let : CompactSpace (Iic b) := isCompact_iff_compactSpace.mp isClosed_Iic.isCompact
  let : Nonempty (Iic b) := ⟨⟨0, b.property.1⟩⟩
  let : Nonempty (Icc c d) := ⟨⟨c, le_rfl, hcd⟩⟩
  let l (x : Path) := x.restrict (Iic b)
  let r (x : Path) := x.restrict (Icc c d)
  have H : ∀ᵐ x ∂Law, actualArityBridgeMinimum (l x) ≠ actualArityBridgeMinimum (r x) := by
    change ∀ᵐ x ∂(standardWienerPathLaw.toMeasure.map (actualMarkedBridgeWiener 0)), _
    apply (ae_map_iff (measurable_actualMarkedBridgeWiener 0).aemeasurable
      (isClosed_eq (continuous_actualArityBridgeMinimum.comp (ContinuousMap.continuous_restrict _))
        (continuous_actualArityBridgeMinimum.comp
          (ContinuousMap.continuous_restrict _))).isOpen_compl.measurableSet).mpr
    rw [actual_centerZero_map]
    exact actualArityBridge_separated_interval_minima_ne hbc hcd hd
  filter_upwards [H] with x hx
  intro u v hu hv hv' he h
  obtain ⟨a, ha⟩ : ∃ a : Iic b, actualArityBridgeMinimum (l x) = x a := ⟨_, rfl⟩
  obtain ⟨b', hb⟩ : ∃ a : Icc c d, actualArityBridgeMinimum (r x) = x a := ⟨_, rfl⟩
  have hl : actualArityBridgeMinimum (l x) = x u :=
    le_antisymm (actualArityBridgeMinimum_le (l x) ⟨u, hu⟩)
      ((h _ (a.property.trans (hbc.le.trans hcd))).trans_eq ha.symm)
  have hr : actualArityBridgeMinimum (r x) = x u :=
    le_antisymm ((actualArityBridgeMinimum_le (r x) ⟨v, hv, hv'⟩).trans_eq he.symm)
      ((h _ b'.property.2).trans_eq hb.symm)
  exact hx (hl.trans hr.symm)

private abbrev QTime := Set.Icc (0 : ℚ) 1

private def pt (q : QTime) : I :=
  ⟨q.val, by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩

private theorem middle {a b : I} (hab : a < b) : ∃ r : QTime, a < pt r ∧ pt r < b := by
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (show a.val < b.val from hab)
  refine ⟨⟨r, ?_, ?_⟩, hr, hr'⟩
  · exact_mod_cast a.property.1.trans hr.le
  · exact_mod_cast hr'.le.trans b.property.2

private def Anchored (x : Path) : Prop :=
  ∀ u v t : I, u < v → v < t → x u = x v → (∀ w < t, x u ≤ x w) → False

private theorem ae_anchor : ∀ᵐ x ∂Law, Anchored x := by
  have h : ∀ᵐ x ∂Law, ∀ b c d : QTime, pt b < pt c → pt c ≤ pt d → (pt d : ℝ) < 1 →
      ∀ u v : I, u ≤ pt b → pt c ≤ v → v ≤ pt d → x u = x v →
        (∀ w ≤ pt d, x u ≤ x w) → False :=
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun c => ae_all_iff.mpr fun d =>
      ae_all_iff.mpr fun hb => ae_all_iff.mpr fun hc => ae_all_iff.mpr fun hd =>
        anchor_ne _ _ _ hb hc hd
  filter_upwards [h] with x hx
  intro u v t hu hv he hm
  obtain ⟨b, hb, hb'⟩ := middle hu
  obtain ⟨c, hc, hc'⟩ := middle hb'
  obtain ⟨d, hd, hd'⟩ := middle hv
  exact hx b c d hc (hc'.trans hd).le (lt_of_lt_of_le hd' t.property.2)
    u v hb.le hc'.le hd.le he (fun w hw => hm w (hw.trans_lt hd'))

private theorem all_anchors :
    ∀ᵐ x ∂Law, ∀ q : ℚ, Anchored (Rotation x ((q : ℝ) : Circle)) := by
  apply ae_all_iff.mpr
  intro q
  let f (x : Path) := Rotation x ((q : ℝ) : Circle)
  have h : Law.map f = Law :=
    congrArg ProbabilityMeasure.toMeasure (actualMarkedBridgeWienerLaw_cyclic_invariance _)
  have hf : Continuous f := continuous_actualArityBridgeCircularRotation.comp
    (continuous_id.prodMk continuous_const)
  exact ae_of_ae_map hf.measurable.aemeasurable (p := Anchored) (by rw [h]; exact ae_anchor)

private local instance positivePeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem unique_rotations (x : Path)
    (hx : ∀ q : ℚ, Anchored (Rotation x ((q : ℝ) : Circle))) (a : Circle) :
    InnerUnique (Rotation x a) := by
  let r := (AddCircle.equivIco (1 : ℝ) 0 a).val
  have hr : (r : Circle) = a := AddCircle.coe_equivIco
  intro s u v t hsu huv hvt he hm
  change s.val < u.val at hsu
  change u.val < v.val at huv
  change v.val < t.val at hvt
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (add_lt_add_right hsu r)
  let b := (q : ℝ) - r
  have hsb : s.val < b := by unfold b; linarith only [hq]
  have hbu : b < u.val := by unfold b; linarith only [hq']
  have hb := s.property.1.trans hsb.le
  let U : I := ⟨u.val - b, sub_nonneg.mpr hbu.le,
    (sub_le_self _ hb).trans u.property.2⟩
  let V : I := ⟨v.val - b, sub_nonneg.mpr (hbu.trans huv).le,
    (sub_le_self _ hb).trans v.property.2⟩
  let T : I := ⟨t.val - b, sub_nonneg.mpr ((hbu.trans huv).trans hvt).le,
    (sub_le_self _ hb).trans t.property.2⟩
  let Q : Circle := ((q : ℝ) : Circle)
  let c := actualArityBridgePeriodic x a - actualArityBridgePeriodic x Q
  have H (w W : I) (h : w.val - b = W.val) :
      Rotation x Q W = Rotation x a w + c := by
    have heq : Q + (W.val : Circle) = a + (w.val : Circle) := by
      rw [← hr, ← AddCircle.coe_add]
      change ((q : ℝ) : Circle) + (W.val : Circle) = _
      rw [← AddCircle.coe_add, show (q : ℝ) + W.val = r + w.val by
        unfold b at h
        linarith only [h]]
      exact AddCircle.coe_add ..
    change actualArityBridgePeriodic x (Q + (W.val : Circle)) -
        actualArityBridgePeriodic x Q = actualArityBridgePeriodic x (a + (w.val : Circle)) -
          actualArityBridgePeriodic x a + c
    rw [heq]
    unfold c
    ring
  refine hx q U V T (sub_lt_sub_right huv b) (sub_lt_sub_right hvt b) ?_ ?_
  · exact (H u U rfl).trans ((congrArg (· + c) he).trans (H v V rfl).symm)
  intro W hW
  have h₁ : s.val < W.val + b := hsb.trans_le (le_add_of_nonneg_left W.property.1)
  have h₂ : W.val + b < t.val := lt_sub_iff_add_lt.mp hW
  let w : I := ⟨W.val + b, s.property.1.trans h₁.le, h₂.le.trans t.property.2⟩
  change Rotation x Q U ≤ Rotation x Q W
  rw [H u U rfl, H w W (add_sub_cancel_right W.val b)]
  exact add_le_add_left (hm w ⟨h₁, h₂⟩) c

/-- Interior minima on any one interval are unique almost surely for the
normalized excursion law on continuous paths. -/
theorem ae_normalized_innerUnique :
    ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      InnerUnique (originalNormalizedRadialUnitPath e) := by
  have hs : Measurable shiftedAtMinimum :=
    continuous_actualArityBridgeCircularRotation.measurable.comp
    measurable_actualArityBridgeAttachMinimum
  have h : ∀ᵐ x ∂Law.map shiftedAtMinimum, InnerUnique x := by
    apply (ae_map_iff hs.aemeasurable measurableSet_innerUnique).mpr
    filter_upwards [all_anchors] with x hx
    exact unique_rotations x hx _
  rw [actual_minimumRootedArityBridge_excursion_path_law] at h
  have hS : Measurable (fun e => arityScale • originalNormalizedRadialUnitPath e) :=
    (measurable_const (a := arityScale)).smul measurable_originalNormalizedRadialUnitPath
  filter_upwards [ae_of_ae_map hS.aemeasurable h] with e he
  intro s u v t hu hv ht heq hw
  exact he s u v t hu hv ht (congrArg (arityScale * ·) heq)
    (fun w hm => mul_le_mul_of_nonneg_left (hw w hm) (Real.sqrt_nonneg _))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
