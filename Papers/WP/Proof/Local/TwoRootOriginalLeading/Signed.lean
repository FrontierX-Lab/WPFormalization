import Papers.WP.Proof.Local.TwoRootOriginalLeading.Moment
import Papers.WP.Proof.Local.NonannularSignedVariance.Parts
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.SignedRate

/-! Signed polarization on the very same physical leading cut classes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter
open scoped Classical UpperHalfPlane MatrixGroups ENNReal Topology
universe u v w z

namespace WP.V5.Stage1.OriginalLeadingPair
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.OuterSigned WP.V5.RawFibre WP.V5.RootLength WP.V5.ActualCutFibres WP.V5.ActualSignedFibre
open WP.V5.Local.ParabolicMean WP.V5.Local.NonannularSigned
open WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.PairSigned WP.V5.Stage1.PairKernelLimit
open WP.V5.Stage1.NonannularPairPartition WP.V5.Stage1.NonannularPrintedMean

private theorem nn_of_positiveTest {R : ℝ} {j : ℕ} (f : BorelWindowTest R j) :
    (fun x => ENNReal.ofReal (extendWindowTest (positiveTest f).val x)) =
      fun x => ENNReal.ofReal (extendWindowTest f.val x) := by
  funext x
  rw [extend_positiveTest]
  by_cases hx : 0 ≤ extendWindowTest f.val x
  · rw [max_eq_left hx]
  · rw [max_eq_right (le_of_not_ge hx),ENNReal.ofReal_zero,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]

private theorem nn_of_negativeTest {R : ℝ} {j : ℕ} (f : BorelWindowTest R j) :
    (fun x => ENNReal.ofReal (extendWindowTest (negativeTest f).val x)) =
      fun x => ENNReal.ofReal (-extendWindowTest f.val x) := by
  simpa only [negativeTest,extend_negateTest] using nn_of_positiveTest (negateTest f)

section Physical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) {g n : ℕ} (hs : WP.Stable g n)
  (R : ℝ) (j : ℕ) (f q : BorelWindowTest R j)

/-- Signed weighting on the exact original leading part of the physical
ordered two-root catalogue, with the original cutoff and factorial. -/
def originalLeadingDisjointSignedSum (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  let L (p t : BorelWindowTest R j) := (originalWPLeadingDisjointWindowSum A hc (hstable := hs) W0 R R j j
    (fun x => ENNReal.ofReal (extendWindowTest p.val x))
    (fun x => ENNReal.ofReal (extendWindowTest t.val x)) X).toReal
  L (positiveTest f) (positiveTest q) - L (positiveTest f) (negativeTest q) -
    L (negativeTest f) (positiveTest q) + L (negativeTest f) (negativeTest q)

/-- The signed division into leading and nonleading retains every
original disjoint carrier pair and takes place on the same surface. -/
theorem original_signed_disjoint_pair_partition (hR : 0 ≤ R) (hj : 0 < j)
    (X : G.Moduli g n (fun _ => 0)) :
    originalSignedDisjointPairSum (SB := SB) A hc hs R R j j (extendWindowTest f.val)
      (extendWindowTest q.val) X =
    originalLeadingDisjointSignedSum W0 hs R j f q X +
      originalNonleadingDisjointSignedSum W0 hs R R j j f q X := by
  let β := sourceCuspEquiv W0 g n hs
  let D (p t : BorelWindowTest R j) := originalDisjointPairSum (SB := SB) A hc hs R R j j
    (fun x => ENNReal.ofReal (extendWindowTest p.val x))
    (fun x => ENNReal.ofReal (extendWindowTest t.val x)) X
  let L (p t : BorelWindowTest R j) := originalLeadingDisjointWindowSum (SB := SB) A hc β hs R R j j
    (fun x => ENNReal.ofReal (extendWindowTest p.val x))
    (fun x => ENNReal.ofReal (extendWindowTest t.val x)) X
  let N (p t : BorelWindowTest R j) := originalNonleadingDisjointWindowSum (SB := SB) A hc β hs R R j j
    (fun x => ENNReal.ofReal (extendWindowTest p.val x))
    (fun x => ENNReal.ofReal (extendWindowTest t.val x)) X
  have hPart (p t : BorelWindowTest R j) (hp : ∀ x, 0 ≤ p.val x) (ht : ∀ x, 0 ≤ t.val x) :
      (D p t).toReal = (L p t).toReal + (N p t).toReal := by
    have hpM := (measurable_extendWindowTest p.val p.property.1).ennreal_ofReal
    have htM := (measurable_extendWindowTest t.val t.property.1).ennreal_ofReal
    have hEq : D p t = L p t + N p t :=
      original_disjoint_pair_window_partition A hc β hs R R hR hR j j _ hpM _ htM X
    have hFin : D p t ≠ ⊤ := by
      have he := original_positive_source_product_partition (SB := SB) A hc hs R hR j hj p t hp ht X
      apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      rw [he]
      exact le_self_add
    have hL : L p t ≠ ⊤ := ne_top_of_le_ne_top hFin (hEq ▸ le_self_add)
    have hN : N p t ≠ ⊤ := ne_top_of_le_ne_top hFin (hEq ▸ le_add_self)
    rw [hEq,ENNReal.toReal_add hL hN]
  let fp := positiveTest f
  let fn := negativeTest f
  let qp := positiveTest q
  let qn := negativeTest q
  have hPos (p : BorelWindowTest R j) (x : WindowTuple R j) : 0 ≤ (positiveTest p).val x :=
    le_max_right _ _
  have hNeg (p : BorelWindowTest R j) (x : WindowTuple R j) : 0 ≤ (negativeTest p).val x :=
    le_max_right _ _
  have hFull := original_signed_pair_parts (SB := SB) A hc hs W0 R R hR hR j j f q X
  rw [←nn_of_positiveTest f,←nn_of_positiveTest q,←nn_of_negativeTest f,←nn_of_negativeTest q] at hFull
  rw [hFull]
  unfold originalLeadingDisjointSignedSum originalNonleadingDisjointSignedSum
  simp only [extend_negWindowTest,←nn_of_positiveTest f,←nn_of_positiveTest q,
    ←nn_of_negativeTest f,←nn_of_negativeTest q]
  change (D fp qp).toReal-(D fp qn).toReal-(D fn qp).toReal+(D fn qn).toReal =
    ((L fp qp).toReal-(L fp qn).toReal-(L fn qp).toReal+(L fn qn).toReal) +
    ((N fp qp).toReal-(N fp qn).toReal-(N fn qp).toReal+(N fn qn).toReal)
  rw [hPart fp qp (hPos f) (hPos q),hPart fp qn (hPos f) (hNeg q),
    hPart fn qp (hNeg f) (hPos q),hPart fn qn (hNeg f) (hNeg q)]
  ring

end Physical

section PositiveDensity

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (Ls : Fin n → ℝ) (hLs : ∀ i, 0 ≤ Ls i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral Ls),
    F g n st Ls hLs R hR j hj f ((S0.typeSource g n st).toOriginal Ls hLs (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral Ls rho)
        R j (extendWindowTest f.val))

include hF in
/-- The original signed leading pair and original signed full disjoint
pair both have the printed product limit in Appendix W.5. -/
theorem original_signed_leading_pair_factorization
    (T : MulticurveTopology.{0,v,w,z} G H) (FH : FixedFrameHaarGeometry)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f q : BorelWindowTest R j) :
    let μ m := wpProbability G (gs m) (ns m)
    let a m := physicalArea (gs m) (ns m)
    let α (p : BorelWindowTest R j) := (lam/(2*Real.pi*(2+lam))) *
      fullPrintedPlanarFormula F lam R hR j hj p
    Tendsto (fun m => ∫ X, originalLeadingDisjointSignedSum W0 (hs m) R j f q X/(a m)^2 ∂μ m)
        atTop (𝓝 (α f*α q)) ∧
    Tendsto (fun m => ∫ X, originalSignedDisjointPairSum (SB := SB) A hc (hs m) R R j j
      (extendWindowTest f.val) (extendWindowTest q.val) X/(a m)^2 ∂μ m)
        atTop (𝓝 (α f*α q)) := by
  intro μ a α
  let (m : ℕ) : IsProbabilityMeasure (μ m) := source_wp_probability (G := G) (gs m) (ns m) (hs m)
  let s m := ENNReal.ofReal (((a m)^2)⁻¹)
  let β m := sourceCuspEquiv W0 (gs m) (ns m) (hs m)
  let TNN (p : BorelWindowTest R j) := fun x => ENNReal.ofReal (extendWindowTest p.val x)
  let L m (p t : BorelWindowTest R j) := originalLeadingDisjointWindowSum (SB := SB)
    A hc (β m) (hs m) R R j j (TNN p) (TNN t)
  let D m (p t : BorelWindowTest R j) := originalDisjointPairSum (SB := SB)
    A hc (hs m) R R j j (TNN p) (TNN t)
  let M m (p t : BorelWindowTest R j) := (s m*∫⁻ X,L m p t X ∂μ m).toReal
  let Q m (p t : BorelWindowTest R j) := (s m*∫⁻ X,D m p t X ∂μ m).toReal
  let fp := positiveTest f
  let fn := negativeTest f
  let qp := positiveTest q
  let qn := negativeTest q
  have hPos (p : BorelWindowTest R j) (x : WindowTuple R j) : 0 ≤ (positiveTest p).val x :=
    le_max_right _ _
  have hNeg (p : BorelWindowTest R j) (x : WindowTuple R j) : 0 ≤ (negativeTest p).val x :=
    le_max_right _ _
  have hα (p : BorelWindowTest R j) : α p = α (positiveTest p)-α (negativeTest p) := by
    let U (t : BorelWindowTest R j) m (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
      sourceSigned (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X)
        (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest t.val) / (a m)
    have hMean (t : BorelWindowTest R j) : Tendsto (fun m => ∫ X,U t m X ∂μ m) atTop (𝓝 (α t)) :=
      actual_nonannular_printed_mean_areascale_tendsto W0 S0 F hF T
        gs ns hs hg lam hlam hd R hR j hj t
    have hSplit : ∀ᶠ m in atTop, (∫ X,U (positiveTest p) m X ∂μ m) -
        (∫ X,U (negativeTest p) m X ∂μ m) = ∫ X,U p m X ∂μ m := by
      filter_upwards [hg.eventually_ge_atTop 3] with m hm
      have hp : MemLp (U (positiveTest p) m) 2 (μ m) :=
        actual_nonnegative_nonannular_memLp_two A hc SB W0 S0 T (gs m) (ns m) hm (hs m)
          R hR j hj (positiveTest p) (hPos p)
      have hn : MemLp (U (negativeTest p) m) 2 (μ m) :=
        actual_nonnegative_nonannular_memLp_two A hc SB W0 S0 T (gs m) (ns m) hm (hs m)
          R hR j hj (negativeTest p) (hNeg p)
      rw [←integral_sub (hp.integrable (by norm_num)) (hn.integrable (by norm_num))]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro X
      change U (positiveTest p) m X-U (negativeTest p) m X = U p m X
      dsimp only [U]
      rw [actual_sourceSigned_parts SB (hs m) X R hR j p,sub_div]
    exact tendsto_nhds_unique (hMean p) (((hMean (positiveTest p)).sub
      (hMean (negativeTest p))).congr' hSplit)
  have hFLim (p t : BorelWindowTest R j) (hp : ∀ x, 0 ≤ p.val x) (ht : ∀ x, 0 ≤ t.val x) :
      Tendsto (fun m => M m p t) atTop (𝓝 (α p*α t)) ∧
        Tendsto (fun m => Q m p t) atTop (𝓝 (α p*α t)) :=
    original_leading_and_disjoint_pair_factorization W0 S0 F hF T FH gs ns hs hg lam hlam hd
      R hR j hj p t hp ht
  have hLim1 := hFLim fp qp (hPos f) (hPos q)
  have hLim2 := hFLim fp qn (hPos f) (hNeg q)
  have hLim3 := hFLim fn qp (hNeg f) (hPos q)
  have hLim4 := hFLim fn qn (hNeg f) (hNeg q)
  have hαRing : α fp*α qp - α fp*α qn - α fn*α qp + α fn*α qn = α f*α q := by
    rw [hα f,hα q]
    dsimp only [fp,fn,qp,qn]
    ring
  have hLead (p t : BorelWindowTest R j) (hp : ∀ x, 0 ≤ p.val x) (ht : ∀ x, 0 ≤ t.val x) :
      ∀ᶠ m in atTop, Integrable (fun X => (L m p t X).toReal) (μ m) ∧
        (∫ X,(L m p t X).toReal ∂μ m) = (∫⁻ X,L m p t X ∂μ m).toReal := by
    obtain ⟨_,_,hM⟩ := original_leading_pair_moment_comparison A hc R hR j hj p t hp ht
      W0 S0 T FH gs ns hs hg lam hlam hd
    filter_upwards [hM] with m hm
    have hL : Measurable (L m p t) := hm.1
    have hpM : Measurable (TNN p) := (measurable_extendWindowTest p.val p.property.1).ennreal_ofReal
    have htM : Measurable (TNN t) := (measurable_extendWindowTest t.val t.property.1).ennreal_ofReal
    obtain ⟨C,hC,hCb⟩ := p.property.2
    obtain ⟨K,hK,hKb⟩ := t.property.2
    have hBound (b : BorelWindowTest R j) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x, |b.val x| ≤ B) :
        ∀ x, TNN b x ≤ ENNReal.ofReal B := by
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using extendWindowTest_bound b.val B hB
          (fun y => by simpa only [Real.norm_eq_abs] using h y) x)
    have hDFin : (∫⁻ X,D m p t X ∂μ m) ≠ ⊤ :=
      original_pair_WP_NN_finite (SB := SB) (gs m) (ns m) (hs m) R R hR hR j j hj hj
        (TNN p) hpM (TNN t) htM (ENNReal.ofReal C) (ENNReal.ofReal K)
        ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hBound p C hC hCb) (hBound t K hK hKb)
    have hFin : (∫⁻ X,L m p t X ∂μ m) ≠ ⊤ := by
      apply ne_top_of_le_ne_top hDFin (lintegral_mono ?_)
      intro X
      change L m p t X ≤ D m p t X
      have hS := original_disjoint_pair_window_partition (SB := SB) A hc (β m) (hs m) R R hR hR j j
        (TNN p) hpM (TNN t) htM X
      change D m p t X = L m p t X + _ at hS
      rw [hS]
      exact le_self_add
    exact ⟨integrable_toReal_of_lintegral_ne_top hL.aemeasurable hFin,
      integral_toReal hL.aemeasurable (ae_lt_top hL hFin)⟩
  have hScale (m : ℕ) (x : ℝ≥0∞) : (s m*x).toReal = x.toReal/(a m)^2 := by
    unfold s
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)),div_eq_mul_inv,mul_comm]
  have hLeadingLimit := ((hLim1.1.sub hLim2.1).sub hLim3.1).add hLim4.1
  have hDisjointLimit := ((hLim1.2.sub hLim2.2).sub hLim3.2).add hLim4.2
  rw [hαRing] at hLeadingLimit hDisjointLimit
  constructor
  · apply hLeadingLimit.congr'
    filter_upwards [hLead fp qp (hPos f) (hPos q),hLead fp qn (hPos f) (hNeg q),
        hLead fn qp (hNeg f) (hPos q),hLead fn qn (hNeg f) (hNeg q)] with m h1 h2 h3 h4
    simp only [M,hScale]
    rw [integral_div]
    change _ = (∫ X,(L m fp qp X).toReal-(L m fp qn X).toReal-(L m fn qp X).toReal+
      (L m fn qn X).toReal ∂μ m)/(a m)^2
    have hAdd := integral_add ((h1.1.sub h2.1).sub h3.1) h4.1
    have hSub := integral_sub (h1.1.sub h2.1) h3.1
    have hSub' := integral_sub h1.1 h2.1
    simp only [Pi.sub_apply] at hAdd hSub hSub'
    rw [hAdd,hSub,hSub',h1.2,h2.2,h3.2,h4.2]
    ring
  · apply hDisjointLimit.congr'
    filter_upwards [hg.eventually_ge_atTop 3] with m hm
    have h11 : (gs m,ns m) ≠ (1,1) := by intro e; have h := congrArg Prod.fst e; change gs m=1 at h; omega
    have h20 : (gs m,ns m) ≠ (2,0) := by intro e; have h := congrArg Prod.fst e; change gs m=2 at h; omega
    have he := (original_signed_pair_expectation_parts (SB := SB) W0 S0 T (gs m) (ns m) (hs m)
      h11 h20 R R hR hR j j hj hj f q).2
    rw [←nn_of_positiveTest f,←nn_of_positiveTest q,←nn_of_negativeTest f,←nn_of_negativeTest q] at he
    rw [integral_div,he]
    simp only [Q,hScale,fp,fn,qp,qn,TNN,D,μ]
    ring

end PositiveDensity

end WP.V5.Stage1.OriginalLeadingPair
