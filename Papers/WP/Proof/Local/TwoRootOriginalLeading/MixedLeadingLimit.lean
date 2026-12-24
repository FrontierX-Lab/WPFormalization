import Papers.WP.Proof.Local.AnnularSecondMoment.MixedLeadingMean
import Papers.WP.Proof.Local.TwoRootOriginalLeading.MixedMoment

/-! Leading mixed original geometric pairs have the same printed limit
as the complete mixed physical product on a single WP surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

universe v w z
open Set MeasureTheory Filter
open scoped Classical UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.Stage1.OriginalLeadingPair
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Local.AnnularVariance WP.V5.Local.ParabolicMean WP.V5.Local.FactorialConcentration
open WP.V5.Local.ActualFullConcentration WP.V5.Local.FixedTuple WP.V5.Local.CarrierIntegrability
open WP.V5.Local.NonannularSigned WP.V5.Stage1.AnnularBound
open WP.V5.Stage1.MixedCarrierWaist WP.V5.Stage1.NonannularPairPartition WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.CyclicUnfold WP.V5.AnnularMean
open WP.V5.OuterSigned WP.V5.FiniteMean
open WP.V5.RootLength WP.V5.RawFibre WP.V5.ActualCutFibres WP.V5.ActualSignedFibre

private theorem extend_nonnegative {R : ℝ} {j : ℕ} (f : BorelWindowTest R j)
    (hf : ∀ a, 0 ≤ f.val a) (a : Fin j → PSL2) : 0 ≤ extendWindowTest f.val a := by
  unfold extendWindowTest
  split_ifs with h
  · exact hf ⟨a,h⟩
  · exact le_rfl

private theorem annular_weight_nonnegative {R : ℝ} {j : ℕ} (q : BorelWindowTest R j)
    (hq : ∀ a, 0 ≤ q.val a) (L : ℝ) :
    0 ≤ annularWeight R j q.val L := by
  by_cases hp : 0 < L
  · rw [annularWeight_pos R j q.val L hp]
    unfold WP.V5.Stage1.AnnularBound.hyperbolicWindowFibre hyperbolicSignedFibre
    apply integral_nonneg
    intro fr
    let Γ := hyperbolicModel L hp
    have hpart : (fun a => ENNReal.ofReal (-(extendWindowTest q.val a))) = (fun _ => 0) := by
      funext a
      exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (extend_nonnegative q hq a))
    have hz : quotientTupleSum Γ R j univ (univ_tuple_invariant _ j) (fun _ => 0) fr = 0 := by
      refine Quotient.inductionOn fr ?_
      intro x
      change tupleSum Γ R j univ (fun _ => 0) x = 0
      simp [tupleSum,Set.indicator_apply]
    unfold signedQuotientTupleSum
    rw [hpart,hz,ENNReal.toReal_zero,sub_zero]
    exact ENNReal.toReal_nonneg
  · rw [annularWeight_nonpos R j q.val L (le_of_not_gt hp)]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (S0 : ClassicalBorderedSlices W0)

def originalMixedLeadingMoment {g n : ℕ} (hs : WP.Stable g n)
    (R S : ℝ) (j k : ℕ) (f : BorelWindowTest R j) (q : BorelWindowTest S k) : ℝ :=
  (ENNReal.ofReal ((physicalArea g n)^2)⁻¹ *
    ∫⁻ X, originalPhysicalMixedLeadingExteriorSum A AC.complete_domain W0 hs R S j
      (fun a => ENNReal.ofReal (extendWindowTest f.val a))
      (fun l => ENNReal.ofReal (annularWeight S k q.val l)) X ∂wpProbability G g n).toReal

include MI S0 in
/-- The area-normalized error between the leading geometric mixed sum
and the complete physical product vanishes for both positive tests. -/
theorem original_positive_mixed_leading_exterior_error
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (hf : ∀ x, 0 ≤ f.val x) (hq : ∀ x, 0 ≤ q.val x) :
    Tendsto (fun m => originalMixedLeadingMoment A T AC SB W0 (hs m) R S j k f q -
      ∫ X, originalNonannularStatistic SB (hs m) X R j f.val *
        originalAnnularStatistic A X S k q.val ∂wpProbability G (gs m) (ns m))
      atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨K,hK,hAbsF⟩ := f.property.2
  obtain ⟨J,hJ,hAbsQ⟩ := q.property.2
  have hfB (x : WindowTuple R j) : |f.val x| ≤ K := by simpa only [Real.norm_eq_abs] using hAbsF x
  have hqB (x : WindowTuple S k) : |q.val x| ≤ J := by simpa only [Real.norm_eq_abs] using hAbsQ x
  let μ m := wpProbability G (gs m) (ns m)
  let a m := physicalArea (gs m) (ns m)
  let s m := ENNReal.ofReal ((a m)^2)⁻¹
  let U m (X : G.Moduli (gs m) (ns m) (fun _=>0)) :=
    originalNonannularStatistic SB (hs m) X R j f.val
  let V m (X : G.Moduli (gs m) (ns m) (fun _=>0)) := originalAnnularStatistic A X S k q.val
  let E m := ∫ X, U m X * V m X ∂μ m
  let Y m := s m * ∫⁻ X, originalPhysicalMixedLeadingExteriorSum A AC.complete_domain W0 (hs m) R S j
    (fun t => ENNReal.ofReal (extendWindowTest f.val t))
    (fun t => ENNReal.ofReal (annularWeight S k q.val t)) X ∂μ m
  have hIntF := (actual_nonannular_signed_centered_l2 SB W0 S0 T gs ns hs hg lam hlam hd R hR j hj f).1
  have hIntQ := (original_annular_centered_variance_zero A T AC SB MI gs ns hs hg lam hlam hd
    S hS k hk q.val q.property.1 J hqB).1
  obtain ⟨C,hC,hC0⟩ := original_physical_mixed_leading_mean_squeeze A T AC.complete_domain W0 S0
    R S hR j k hj hk gs ns hs hg lam hlam hd
  let c := C*K*J
  let e m := c*((gs m:ℝ)/a m)^2*(gs m:ℝ)⁻¹
  have hsmall : Tendsto e atTop (𝓝 (0:ℝ)) := by
    have hi : Tendsto (fun m => (gs m:ℝ)⁻¹) atTop (𝓝 (0:ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hg)
    simpa only [mul_zero] using
      (((genus_area_scale_tendsto gs ns hs hg lam hlam hd).pow 2).const_mul c).mul hi
  have hCmp : ∀ᶠ m in atTop, E m - e m ≤ (Y m).toReal ∧ (Y m).toReal ≤ E m := by
    filter_upwards [hIntF,hIntQ,hC0,hg.eventually_ge_atTop 1] with m hUF hVQ hm hg1
    have ha : 0 < a m := physicalArea_pos (gs m) (ns m) (hs m)
    have hg0 : (gs m:ℝ) ≠ 0 := by exact_mod_cast (show gs m ≠ 0 by omega)
    let XType := G.Moduli (gs m) (ns m) (fun _=>0)
    let B (X : XType) := A.model (gs m) (ns m) X
    let reg (X : XType) := SB.regularity (gs m) (ns m) (hs m) X
    let P₀ (X : XType) := FinitePrimitive.originalSupportingPieces (B X)
      (AC.complete_domain (gs m) (ns m) X) (chosenSourceLift (B X).surface)
    let fN := fun t => ENNReal.ofReal (extendWindowTest f.val t)
    let qN := fun t => ENNReal.ofReal (annularWeight S k q.val t)
    let p (X : XType) := sourceNN (B X) (AC.complete_domain (gs m) (ns m) X) (reg X) R j fN *
      actualSimpleSum (B X) S qN
    have hfN := measurable_extendWindowTest f.val f.property.1
    have hxF (a : Fin j → PSL2) : |extendWindowTest f.val a| ≤ K := by
      simpa only [Real.norm_eq_abs] using extendWindowTest_bound f.val K hK hAbsF a
    have hpF (X : XType) : 0 ≤ sourceSigned (B X) (AC.complete_domain _ _ X) (reg X) R j
        (extendWindowTest f.val) :=
      actual_nonnegative_sourceSigned_nonneg (B X) (AC.complete_domain _ _ X) (reg X) R j _
        (extend_nonnegative f hf)
    have hpV (X : XType) : 0 ≤ actualSimpleSum (B X) S (annularWeight S k q.val) :=
      Finset.sum_nonneg fun _ _ => annular_weight_nonnegative q hq _
    have hP (X : XType) : ENNReal.ofReal (U m X * V m X) = s m * p X := by
      have hb := (actual_positive_sourceSigned_eq_physical_carrier_sum (B X)
        (AC.complete_domain _ _ X) (reg X) (chosenSourceLift (B X).surface) (P₀ X)
        R hR j hj (extendWindowTest f.val) hfN (extend_nonnegative f hf) K hxF).2
      have hNN := actual_sourceNN_eq_physical_carrier_sum (B X) (AC.complete_domain _ _ X) (reg X)
        (P₀ X) R j hj fN hfN.ennreal_ofReal
      rw [←hNN] at hb
      have hV : V m X = actualSimpleSum (B X) S (annularWeight S k q.val)/(a m) := by
        dsimp only [V,originalAnnularStatistic,a,B]
        rw [source_annular_sum_eq _ S k hk q.val]
      have hN : ENNReal.ofReal (actualSimpleSum (B X) S (annularWeight S k q.val)) =
          actualSimpleSum (B X) S qN :=
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => annular_weight_nonnegative q hq _)
      have hEq (x y : ℝ) : x/(a m)*(y/(a m)) = ((a m)^2)⁻¹*(x*y) := by
        rw [div_eq_mul_inv,div_eq_mul_inv,pow_two,mul_inv_rev]
        ac_rfl
      rw [hV]
      change ENNReal.ofReal (_/(a m)*(_/(a m))) = _
      rw [hEq,ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),ENNReal.ofReal_mul (hpF X),hb,hN]
    have hPos (X : XType) : 0 ≤ U m X * V m X := by
      apply mul_nonneg (div_nonneg (hpF X) ha.le)
      unfold V originalAnnularStatistic
      rw [source_annular_sum_eq _ S k hk q.val]
      exact div_nonneg (hpV X) ha.le
    have hInt : Integrable (fun X : XType => U m X * V m X) (μ m) := hUF.integrable_mul hVQ
    have hEP : ENNReal.ofReal (E m) = s m * ∫⁻ X, p X ∂μ m := by
      rw [show E m = ∫ X, U m X * V m X ∂μ m from rfl,
        ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hPos)]
      change (∫⁻ X : XType, ENNReal.ofReal (U m X * V m X) ∂μ m) =
        s m * ∫⁻ X, p X ∂μ m
      have heq : (fun X : XType => ENNReal.ofReal (U m X * V m X)) = (fun X => s m * p X) :=
        funext hP
      rw [heq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hEqu : s m * ENNReal.ofReal (C*K*J*(gs m:ℝ)) = ENNReal.ofReal (e m) := by
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
      congr 1
      dsimp only [c,e]
      field_simp [ha.ne',hg0]
    have hrem := hm f q K J hK hJ hfB hqB
    simp only [abs_of_nonneg (annular_weight_nonnegative q hq _)] at hrem
    have hLo : Y m ≤ ENNReal.ofReal (E m) := by
      rw [hEP]
      exact mul_le_mul' le_rfl hrem.1
    have hHi : ENNReal.ofReal (E m) ≤ Y m + ENNReal.ofReal (e m) := by
      rw [hEP,←hEqu,←mul_add]
      exact mul_le_mul' le_rfl hrem.2
    have hE0 : 0 ≤ E m := integral_nonneg hPos
    have hYfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLo
    refine ⟨?_,?_⟩
    · apply sub_le_iff_le_add.mpr
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hYfin,ENNReal.ofReal_ne_top⟩) hHi
      rwa [ENNReal.toReal_ofReal hE0,ENNReal.toReal_add hYfin ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (show 0 ≤ e m by dsimp only [e,c]; positivity)] at h
    · simpa only [ENNReal.toReal_ofReal hE0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hLo
  have hLow : ∀ᶠ m in atTop, -e m ≤ (Y m).toReal-E m := hCmp.mono (fun _ h => by linarith [h.1])
  have hHigh : ∀ᶠ m in atTop, (Y m).toReal-E m ≤ 0 := hCmp.mono (fun _ h => by linarith [h.2])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hsmall.neg) tendsto_const_nhds hLow hHigh

private theorem annular_weight_parts (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (q : BorelWindowTest R j) (L : ℝ) :
    annularWeight R j q.val L =
      annularWeight R j (positiveTest q).val L - annularWeight R j (negativeTest q).val L := by
  by_cases hL : 0 < L
  · rw [annularWeight_pos R j q.val L hL,annularWeight_pos R j (positiveTest q).val L hL,
      annularWeight_pos R j (negativeTest q).val L hL]
    let Γ := hyperbolicModel L hL
    let f := extendWindowTest (positiveTest q).val
    let g := extendWindowTest (negativeTest q).val
    have hI (p : BorelWindowTest R j) : Integrable
        (signedQuotientTupleSum Γ R j univ (univ_tuple_invariant Γ j) (extendWindowTest p.val))
        (frameMeasure Γ) := by
      obtain ⟨C,_,hC⟩ := p.property.2
      exact (universal_window_fibres_integrable L hL R hR j hj p.val p.property.1 C
        (fun t => by simpa only [Real.norm_eq_abs] using hC t)).2
    have hEq : extendWindowTest q.val = fun a => f a - g a := by
      funext a
      simp only [f,g,extend_positiveTest,extend_negativeTest]
      rcases le_total 0 (extendWindowTest q.val a) with h | h
      · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    unfold hyperbolicWindowFibre hyperbolicSignedFibre
    rw [hEq]
    simp_rw [signedQuotientTupleSum_sub]
    exact integral_sub (hI (positiveTest q)) (hI (negativeTest q))
  · simp only [annularWeight_nonpos _ _ _ _ (le_of_not_gt hL),sub_self]

private theorem originalAnnularStatistic_parts {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (q : BorelWindowTest R j) :
    originalAnnularStatistic A X R j q.val =
      originalAnnularStatistic A X R j (positiveTest q).val -
        originalAnnularStatistic A X R j (negativeTest q).val := by
  unfold originalAnnularStatistic
  simp only [source_annular_sum_eq _ R j hj]
  rw [←sub_div]
  unfold actualSimpleSum
  rw [←Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun γ _ => annular_weight_parts R hR j hj q _)

variable (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (Ls : Fin n → ℝ) (hLs : ∀ i, 0 ≤ Ls i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral Ls),
    F g n st Ls hLs R hR j hj f ((S0.typeSource g n st).toOriginal Ls hLs (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral Ls rho)
        R j (extendWindowTest f.val))

include hF MI in
/-- The actual leading exterior geometry has the printed nonnegative
mixed moment limit, with the common physical area on both roots. -/
theorem original_positive_mixed_leading_exterior_limit
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (hf : ∀ x, 0 ≤ f.val x) (hq : ∀ x, 0 ≤ q.val x) :
    Tendsto (fun m => originalMixedLeadingMoment A T AC SB W0 (hs m) R S j k f q)
      atTop (𝓝 (((lam/(2*Real.pi*(2+lam))) * fullPrintedPlanarFormula F lam R hR j hj f) *
        annularLimit (G := G) lam S k q.val)) := by
  have hErr := original_positive_mixed_leading_exterior_error A T AC SB W0 MI S0 gs ns hs hg
    lam hlam hd R S hR hS j k hj hk f q hf hq
  have hTrue := original_annular_nonannular_mixed_limit A T AC SB W0 MI S0 F hF gs ns hs hg
    lam hlam hd R S hR hS j k hj hk f q
  simpa only [zero_add,sub_add_cancel] using hErr.add hTrue

include hF MI in
/-- The genuine leading mixed moment for arbitrary signed bounded Borel
tests, by the positive and negative parts of the original physical
weights. Both factors use the same untruncated WP draw and area. -/
theorem original_signed_mixed_leading_exterior_limit
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let L m (p : BorelWindowTest R j) (t : BorelWindowTest S k) :=
      originalMixedLeadingMoment A T AC SB W0 (hs m) R S j k p t
    Tendsto (fun m => L m (positiveTest f) (positiveTest q) - L m (positiveTest f) (negativeTest q) -
        L m (negativeTest f) (positiveTest q) + L m (negativeTest f) (negativeTest q))
      atTop (𝓝 (((lam/(2*Real.pi*(2+lam))) * fullPrintedPlanarFormula F lam R hR j hj f) *
        annularLimit (G := G) lam S k q.val)) := by
  intro L
  let μ m := wpProbability G (gs m) (ns m)
  let XType m := G.Moduli (gs m) (ns m) (fun _ => 0)
  let U m (p : BorelWindowTest R j) (X : XType m) := originalNonannularStatistic SB (hs m) X R j p.val
  let V m (t : BorelWindowTest S k) (X : XType m) := originalAnnularStatistic A X S k t.val
  let E m (p : BorelWindowTest R j) (t : BorelWindowTest S k) :=
    ∫ X, U m p X * V m t X ∂μ m
  let fp := positiveTest f
  let fn := negativeTest f
  let qp := positiveTest q
  let qn := negativeTest q
  have hErr (p : BorelWindowTest R j) (t : BorelWindowTest S k)
      (hp : ∀ x, 0 ≤ p.val x) (ht : ∀ x, 0 ≤ t.val x) :
      Tendsto (fun m => L m p t - E m p t) atTop (𝓝 0) :=
    original_positive_mixed_leading_exterior_error A T AC SB W0 MI S0 gs ns hs hg
      lam hlam hd R S hR hS j k hj hk p t hp ht
  have hFpos : ∀ x, 0 ≤ fp.val x := fun _ => le_max_right _ _
  have hFneg : ∀ x, 0 ≤ fn.val x := fun _ => le_max_right _ _
  have hQpos : ∀ x, 0 ≤ qp.val x := fun _ => le_max_right _ _
  have hQneg : ∀ x, 0 ≤ qn.val x := fun _ => le_max_right _ _
  have hIF (p : BorelWindowTest R j) : ∀ᶠ m in atTop, MemLp (U m p) 2 (μ m) :=
    (actual_nonannular_signed_centered_l2 SB W0 S0 T gs ns hs hg lam hlam hd R hR j hj p).1
  have hIQ (t : BorelWindowTest S k) : ∀ᶠ m in atTop, MemLp (V m t) 2 (μ m) := by
    obtain ⟨C, _, hC⟩ := t.property.2
    exact (original_annular_centered_variance_zero A T AC SB MI gs ns hs hg lam hlam hd
      S hS k hk t.val t.property.1 C (fun x => by simpa only [Real.norm_eq_abs] using hC x)).1
  have hParts : ∀ᶠ m in atTop, E m f q = E m fp qp - E m fp qn - E m fn qp + E m fn qn := by
    filter_upwards [hIF fp,hIF fn,hIQ qp,hIQ qn] with m hUp hUn hVp hVn
    have h11 : Integrable (fun X => U m fp X * V m qp X) (μ m) := hUp.integrable_mul hVp
    have h12 : Integrable (fun X => U m fp X * V m qn X) (μ m) := hUp.integrable_mul hVn
    have h21 : Integrable (fun X => U m fn X * V m qp X) (μ m) := hUn.integrable_mul hVp
    have h22 : Integrable (fun X => U m fn X * V m qn X) (μ m) := hUn.integrable_mul hVn
    have hPoint : (fun X => U m f X * V m q X) = fun X =>
        U m fp X * V m qp X - U m fp X * V m qn X - U m fn X * V m qp X +
          U m fn X * V m qn X := by
      funext X
      have hU : U m f X = U m fp X - U m fn X :=
        originalNonannularStatistic_parts SB (hs m) X R hR j f
      have hV : V m q X = V m qp X - V m qn X :=
        originalAnnularStatistic_parts A X S hS k hk q
      rw [hU,hV]
      ring
    unfold E
    have hAdd := integral_add ((h11.sub h12).sub h21) h22
    have hSub := integral_sub (h11.sub h12) h21
    simp only [Pi.sub_apply] at hAdd hSub
    rw [hPoint,hAdd,hSub,integral_sub h11 h12]
  let Z m := L m fp qp - L m fp qn - L m fn qp + L m fn qn
  have hDelta : Tendsto (fun m => Z m - E m f q) atTop (𝓝 (0:ℝ)) := by
    have ht := (((hErr fp qp hFpos hQpos).sub (hErr fp qn hFpos hQneg)).sub
        (hErr fn qp hFneg hQpos)).add (hErr fn qn hFneg hQneg)
    simp only [sub_zero,zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [hParts] with m hm
    dsimp only [Z]
    rw [hm]
    ring
  have hTrue := original_annular_nonannular_mixed_limit A T AC SB W0 MI S0 F hF gs ns hs hg
    lam hlam hd R S hR hS j k hj hk f q
  change Tendsto (fun m => E m f q) atTop _ at hTrue
  simpa only [sub_add_cancel,zero_add] using hDelta.add hTrue

end WP.V5.Stage1.OriginalLeadingPair
