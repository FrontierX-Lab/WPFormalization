import Papers.WP.Proof.Local.NonannularConcentration.Positive
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.AreaRate
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Partition

/-! The original physical leading two-carrier moment in Appendix W.5. -/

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
open WP.V5.BoundedCodes WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Stage1.CoherentLift WP.V5.OuterSigned WP.V5.RawFibre WP.V5.RootLength
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.Local.ParabolicMean
open WP.V5.Stage1.NonannularPairPartition WP.V5.Stage1.NonannularPrintedMean
open WP.V5.Stage1.NonannularConcentration WP.V5.Stage1.OverlapSpatial
open WP.V5.Stage1.OverlapNormalized WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.PairKernelLimit

/-- Vanishing centered second moments decouple two observables sampled on
the same probability space. -/
theorem mixed_integral_tendsto
    {α : ℕ → Type u} [∀ m, MeasurableSpace (α m)]
    (μ : ∀ m, Measure (α m)) [∀ m, IsProbabilityMeasure (μ m)]
    (f q : ∀ m, α m → ℝ) (a b : ℝ)
    (hf : ∀ᶠ m in atTop, MemLp (f m) 2 (μ m))
    (hq : ∀ᶠ m in atTop, MemLp (q m) 2 (μ m))
    (hMeanF : Tendsto (fun m => ∫ x, f m x ∂μ m) atTop (𝓝 a))
    (hMeanQ : Tendsto (fun m => ∫ x, q m x ∂μ m) atTop (𝓝 b))
    (hVarF : Tendsto (fun m => ∫ x, (f m x - ∫ y, f m y ∂μ m)^2 ∂μ m) atTop (𝓝 0))
    (hVarQ : Tendsto (fun m => ∫ x, (q m x - ∫ y, q m y ∂μ m)^2 ∂μ m) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x, f m x * q m x ∂μ m) atTop (𝓝 (a*b)) := by
  let F m := ∫ x, f m x ∂μ m
  let Q m := ∫ x, q m x ∂μ m
  let A m (x : α m) := f m x - F m
  let B m (x : α m) := q m x - Q m
  have hCov : Tendsto (fun m => ∫ x, A m x * B m x ∂μ m) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hVar : Tendsto (fun m => ((∫ x, (A m x)^2 ∂μ m) +
        (∫ x, (B m x)^2 ∂μ m))/2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_add,zero_div] using (hVarF.add hVarQ).div_const 2
    filter_upwards [hf,hq,hVar.eventually_lt_const hε] with m hmF hmQ hmV
    have hA : MemLp (A m) 2 (μ m) := hmF.sub (memLp_const _)
    have hB : MemLp (B m) 2 (μ m) := hmQ.sub (memLp_const _)
    have hP : Integrable (fun x => A m x * B m x) (μ m) := hA.integrable_mul hB
    have hI : Integrable (fun x => ((A m x)^2+(B m x)^2)/2) (μ m) :=
      (hA.integrable_sq.add hB.integrable_sq).div_const 2
    rw [Real.dist_eq,sub_zero]
    calc
      _ ≤ ∫ x, |A m x * B m x| ∂μ m := abs_integral_le_integral_abs
      _ ≤ ∫ x, ((A m x)^2+(B m x)^2)/2 ∂μ m := by
        apply integral_mono hP.abs hI
        intro x
        rw [abs_le]
        constructor
        · nlinarith [sq_nonneg (A m x + B m x)]
        · nlinarith [sq_nonneg (A m x - B m x)]
      _ = ((∫ x, (A m x)^2 ∂μ m)+(∫ x, (B m x)^2 ∂μ m))/2 := by
        rw [integral_div,integral_add hA.integrable_sq hB.integrable_sq]
      _ < ε := hmV
  have h := hCov.add (hMeanF.mul hMeanQ)
  rw [zero_add] at h
  apply Tendsto.congr' ?_ h
  filter_upwards [hf,hq] with m hmF hmQ
  have hProd : Integrable (fun x => f m x * q m x) (μ m) := hmF.integrable_mul hmQ
  have hFI : Integrable (f m) (μ m) := hmF.integrable (by norm_num)
  have hQI : Integrable (q m) (μ m) := hmQ.integrable (by norm_num)
  have hEq : (fun x => A m x * B m x) =
      fun x => f m x * q m x - (F m * q m x + Q m * f m x) + F m * Q m := by
    funext x
    dsimp only [A,B]
    ring
  have hSum : Integrable (fun x => F m * q m x + Q m * f m x) (μ m) :=
    (hQI.const_mul _).add (hFI.const_mul _)
  have hDiff : Integrable (fun x => f m x * q m x - (F m * q m x + Q m * f m x)) (μ m) :=
    hProd.sub hSum
  have hAddInt : (∫ x, f m x * q m x - (F m * q m x + Q m * f m x) + F m * Q m ∂μ m) =
      (∫ x, f m x * q m x - (F m * q m x + Q m * f m x) ∂μ m) + (∫ _ : α m, F m * Q m ∂μ m) :=
    integral_add hDiff (integrable_const _)
  have hSubInt : (∫ x, f m x * q m x - (F m * q m x + Q m * f m x) ∂μ m) =
      (∫ x, f m x * q m x ∂μ m) - (∫ x, F m * q m x + Q m * f m x ∂μ m) :=
    integral_sub hProd hSum
  have hSumInt : (∫ x, F m * q m x + Q m * f m x ∂μ m) =
      F m * (∫ x, q m x ∂μ m) + Q m * (∫ x, f m x ∂μ m) := by
    have hAdd : (∫ x, F m * q m x + Q m * f m x ∂μ m) =
        (∫ x, F m * q m x ∂μ m) + (∫ x, Q m * f m x ∂μ m) :=
      integral_add (hQI.const_mul _) (hFI.const_mul _)
    rw [hAdd,integral_const_mul,integral_const_mul]
  rw [hEq,hAddInt,hSubInt,hSumInt,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  change (∫ x, f m x * q m x ∂μ m)-(F m*Q m+Q m*F m)+F m*Q m+F m*Q m = _
  ring

section Physical

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} {g n : ℕ} (hs : WP.Stable g n)
  (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
  (f q : BorelWindowTest R j) (hf : ∀ x, 0 ≤ f.val x) (hq : ∀ x, 0 ≤ q.val x)

private theorem nonnegative_extendWindowTest (f : BorelWindowTest R j) (hf : ∀ x, 0 ≤ f.val x)
    (x : Fin j → PSL2) : 0 ≤ extendWindowTest f.val x := by
  unfold extendWindowTest
  split_ifs with hx
  · exact hf ⟨x,hx⟩
  · exact le_rfl

include hR hj hf hq in
/-- The unnormalized original mixed moment is the actual disjoint pair
plus the original overlap, for two tests on one fixed tuple window. -/
theorem original_positive_source_product_partition (X : G.Moduli g n (fun _ => 0)) :
    let B := A.model g n X
    let SP := FinitePrimitive.originalSupportingPieces B (hc g n X) (chosenSourceLift B.surface)
    ENNReal.ofReal (sourceSigned B (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f.val)) *
      ENNReal.ofReal (sourceSigned B (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest q.val)) =
      originalDisjointPairSum (SB := SB) A hc hs R R j j
        (fun x => ENNReal.ofReal (extendWindowTest f.val x))
        (fun x => ENNReal.ofReal (extendWindowTest q.val x)) X +
      sourceOverlapIntegral B (hc g n X) (SB.regularity g n hs X) SP R j
        (fun x y => ENNReal.ofReal (extendWindowTest f.val x) *
          ENNReal.ofReal (extendWindowTest q.val y)) := by
  intro B SP
  let l := chosenSourceLift B.surface
  let h := SB.regularity g n hs X
  have hTest (p : BorelWindowTest R j) (hp : ∀ x, 0 ≤ p.val x) :=
    nonnegative_extendWindowTest R j p hp
  have hMass (p : BorelWindowTest R j) (hp : ∀ x, 0 ≤ p.val x) :
      ENNReal.ofReal (sourceSigned B (hc g n X) h R j (extendWindowTest p.val)) =
        ∑' Y : CarrierImage B (hc g n X) SP, physicalCarrierFibre B (hc g n X) h SP R j
          (fun x => ENNReal.ofReal (extendWindowTest p.val x)) Y := by
    obtain ⟨C,hC,hb⟩ := p.property.2
    exact (actual_positive_sourceSigned_eq_physical_carrier_sum B (hc g n X) h l SP R hR j hj
      (extendWindowTest p.val) (measurable_extendWindowTest p.val p.property.1) (hTest p hp) C
      (fun x => by
        simpa only [Real.norm_eq_abs] using extendWindowTest_bound p.val C hC
          (fun a => by simpa only [Real.norm_eq_abs] using hb a) x)).2
  rw [hMass f hf,hMass q hq]
  exact physical_carrier_product_eq_disjoint_add_overlap B (hc g n X) h SP R j _ _
    (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
    (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal

variable (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)

include S0 hR hj hf hq in
/-- After the same physical area normalization, the original mixed
second moment differs from its leading cut stratum by O(1/g). -/
theorem original_leading_pair_moment_comparison
    (T : MulticurveTopology.{u,v,w,z} G H) (FH : FixedFrameHaarGeometry)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      let β := sourceCuspEquiv W0 (gs m) (ns m) (hs m)
      let μ := wpProbability G (gs m) (ns m)
      let a := physicalArea (gs m) (ns m)
      let L := originalLeadingDisjointWindowSum (SB := SB) A hc β (hs m) R R j j
        (fun x => ENNReal.ofReal (extendWindowTest f.val x))
        (fun x => ENNReal.ofReal (extendWindowTest q.val x))
      let U (p : BorelWindowTest R j) (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
        sourceSigned (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X)
          (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest p.val) / a
      let pairMoment := (ENNReal.ofReal ((a^2)⁻¹) * ∫⁻ X, L X ∂μ).toReal
      let D := originalDisjointPairSum (SB := SB) A hc (hs m) R R j j
        (fun x => ENNReal.ofReal (extendWindowTest f.val x))
        (fun x => ENNReal.ofReal (extendWindowTest q.val x))
      let disjointMoment := (ENNReal.ofReal ((a^2)⁻¹) * ∫⁻ X, D X ∂μ).toReal
      let mixedMoment := ∫ X, U f X * U q X ∂μ
      Measurable L ∧ mixedMoment - C/(gs m : ℝ) ≤ pairMoment ∧
        pairMoment ≤ disjointMoment ∧ disjointMoment ≤ mixedMoment := by
  obtain ⟨K,hK,hbF⟩ := f.property.2
  obtain ⟨Q,hQ,hbQ⟩ := q.property.2
  obtain ⟨Cn,hCn,hN⟩ := original_two_root_nonleading_area_rate W0 S0 T
    R R hR hR j j hj hj gs ns hs hg lam hlam hd
  obtain ⟨Co,N0,hCo,hN0,hO⟩ :=
    original_normalized_overlap_measurable_envelope_positive_compact A T hc W0 S0 FH
      R hR j hj (lam/2) (2*lam) (by positivity) (by linarith)
  refine ⟨(Cn+Co)*K*Q,by positivity,?_⟩
  have hDensity : ∀ᶠ m in atTop, (ns m : ℝ)/(gs m : ℝ) ∈ Icc (lam/2) (2*lam) :=
    (hd.eventually_const_le (by linarith)).and (hd.eventually_le_const (by linarith))
  filter_upwards [hN,hg.eventually_ge_atTop N0,hDensity] with m hN hm hdM
  dsimp only
  let g := gs m
  let n := ns m
  let μ := wpProbability G g n
  let a := physicalArea g n
  let s := ENNReal.ofReal ((a^2)⁻¹)
  let F := fun x => ENNReal.ofReal (extendWindowTest f.val x)
  let J := fun x => ENNReal.ofReal (extendWindowTest q.val x)
  let β := sourceCuspEquiv W0 g n (hs m)
  let L := originalLeadingDisjointWindowSum (SB := SB) A hc β (hs m) R R j j F J
  let D := originalDisjointPairSum (SB := SB) A hc (hs m) R R j j F J
  let N := originalNonleadingDisjointWindowSum (SB := SB) A hc β (hs m) R R j j F J
  let XType := G.Moduli g n (fun _ => 0)
  let U (p : BorelWindowTest R j) (X : XType) :=
    sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n (hs m) X)
      R j (extendWindowTest p.val) / a
  let SP (X : XType) := FinitePrimitive.originalSupportingPieces (A.model g n X) (hc g n X)
    (chosenSourceLift (A.model g n X).surface)
  let O (X : XType) :=
    sourceOverlapIntegral (A.model g n X) (hc g n X) (SB.regularity g n (hs m) X)
      (SP X) R j (fun x y => F x * J y)
  have hg3 : 3 ≤ g := hN0.trans hm
  have h11 : (g,n) ≠ (1,1) := by intro e; have h := congrArg Prod.fst e; change g=1 at h; omega
  have h20 : (g,n) ≠ (2,0) := by intro e; have h := congrArg Prod.fst e; change g=2 at h; omega
  have ha : 0 < a := physicalArea_pos g n (hs m)
  have hmF : Measurable F := (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  have hmJ : Measurable J := (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
  have hmD : Measurable D :=
    (original_disjoint_pair_wp_formula_source_labels A T hc (hs m) W0 S0 h11 h20
      R R hR hR j j F hmF J hmJ).1
  obtain ⟨hmN,hBoundN⟩ := hN f q K Q hK hQ hbF hbQ
  change Measurable N at hmN
  change s*(∫⁻ X,N X ∂μ) ≤ ENNReal.ofReal (Cn*K*Q/(g : ℝ)) at hBoundN
  obtain ⟨Z,hmZ,hDomZ,hBoundZ⟩ :=
    hO g n (hs m) hm hdM (K*Q) (mul_nonneg hK hQ)
  have hBoundO (X : XType) : s * O X ≤ Z X := by
    have hMeas : Measurable (Function.uncurry (fun x y => F x * J y)) :=
      (hmF.comp measurable_fst).mul (hmJ.comp measurable_snd)
    have hTest (x y : Fin j → PSL2) : F x * J y ≤ ENNReal.ofReal (K*Q) := by
      rw [ENNReal.ofReal_mul hK]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_)
      · exact (le_abs_self _).trans (by
          simpa only [Real.norm_eq_abs] using extendWindowTest_bound f.val K hK
            (fun x => by simpa only [Real.norm_eq_abs] using hbF x) x)
      · exact (le_abs_self _).trans (by
          simpa only [Real.norm_eq_abs] using extendWindowTest_bound q.val Q hQ
            (fun x => by simpa only [Real.norm_eq_abs] using hbQ x) y)
    have he := hDomZ SP (fun x y => F x * J y) hMeas hTest X
    rw [SB.actualArea] at he
    change ((ENNReal.ofReal a)^2)⁻¹ * O X ≤ Z X at he
    rw [← ENNReal.ofReal_pow ha.le,← ENNReal.ofReal_inv_of_pos (pow_pos ha 2)] at he
    exact he
  have hPair (X : XType) :
      ENNReal.ofReal (sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n (hs m) X)
        R j (extendWindowTest f.val)) *
      ENNReal.ofReal (sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n (hs m) X)
        R j (extendWindowTest q.val)) = D X + O X :=
    original_positive_source_product_partition A hc (hs m) R hR j hj f q hf hq X
  have hSplit (X : XType) : D X = L X + N X :=
    original_disjoint_pair_window_partition A hc β (hs m) R R hR hR j j F hmF J hmJ X
  have hNTop (X : XType) : N X ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    rw [hPair X,hSplit X,add_assoc]
    exact (le_self_add : N X ≤ N X + O X).trans le_add_self
  have hmL : Measurable L := by
    have hEq : L = D - N := by
      funext X
      change L X = D X - N X
      rw [hSplit X,ENNReal.add_sub_cancel_right (hNTop X)]
    rw [hEq]
    exact hmD.sub hmN
  have hPos (p : BorelWindowTest R j) (hp : ∀ x, 0 ≤ p.val x) (X : XType) :
      0 ≤ sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n (hs m) X)
        R j (extendWindowTest p.val) :=
    actual_nonnegative_sourceSigned_nonneg _ _ _ R j _
      (nonnegative_extendWindowTest R j p hp)
  have hScaled (X : XType) : ENNReal.ofReal (U f X * U q X) = s * L X + s * N X + s * O X := by
    have hba (x y : ℝ) : (x/a)*(y/a) = (a^2)⁻¹*(x*y) := by
      rw [div_eq_mul_inv,div_eq_mul_inv,pow_two,mul_inv_rev]
      ac_rfl
    dsimp only [U]
    rw [hba,ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a)),ENNReal.ofReal_mul (hPos f hf X)]
    change s * _ = _
    rw [hPair X,hSplit X,mul_add,mul_add]
  have hUF : MemLp (U f) 2 μ :=
    actual_nonnegative_nonannular_memLp_two A hc SB W0 S0 T g n hg3 (hs m) R hR j hj f hf
  have hUQ : MemLp (U q) 2 μ :=
    actual_nonnegative_nonannular_memLp_two A hc SB W0 S0 T g n hg3 (hs m) R hR j hj q hq
  have hInt : Integrable (fun X => U f X * U q X) μ := hUF.integrable_mul hUQ
  have hIntEq :
      (∫⁻ X, ENNReal.ofReal (U f X * U q X) ∂μ) = ENNReal.ofReal (∫ X, U f X * U q X ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun X =>
      mul_nonneg (div_nonneg (hPos f hf X) ha.le) (div_nonneg (hPos q hq X) ha.le))).symm
  have hLo : s * (∫⁻ X, L X ∂μ) ≤ ENNReal.ofReal (∫ X, U f X * U q X ∂μ) := by
    rw [←hIntEq,←lintegral_const_mul s hmL]
    exact lintegral_mono fun X => by
      rw [hScaled]
      exact le_self_add.trans le_self_add
  have hUp : ENNReal.ofReal (∫ X, U f X * U q X ∂μ) ≤
      s * (∫⁻ X, L X ∂μ) + ENNReal.ofReal ((Cn+Co)*K*Q/(g : ℝ)) := by
    rw [←hIntEq]
    calc
      _ ≤ ∫⁻ X, (s * L X+s * N X)+Z X ∂μ := by
        apply lintegral_mono
        intro X
        change ENNReal.ofReal (U f X * U q X) ≤ s * L X+s * N X+Z X
        rw [hScaled]
        exact add_le_add le_rfl (hBoundO X)
      _ = s*(∫⁻ X,L X ∂μ)+s*(∫⁻ X,N X ∂μ)+(∫⁻ X,Z X ∂μ) := by
        rw [lintegral_add_right _ hmZ,lintegral_add_left (hmL.const_mul s),
          lintegral_const_mul _ hmL,lintegral_const_mul _ hmN]
      _ ≤ _ := by
        apply (add_le_add (add_le_add le_rfl hBoundN) hBoundZ).trans
        rw [add_assoc,← ENNReal.ofReal_add (by positivity) (by positivity)]
        rw [show Cn*K*Q/(g : ℝ)+Co*(K*Q)/(g : ℝ)=(Cn+Co)*K*Q/(g : ℝ) by ring]
  have hIntPos : 0 ≤ ∫ X, U f X * U q X ∂μ :=
    integral_nonneg fun X => mul_nonneg (div_nonneg (hPos f hf X) ha.le) (div_nonneg (hPos q hq X) ha.le)
  have hTermTop : s * (∫⁻ X,L X ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLo
  have hFull : s * (∫⁻ X,D X ∂μ) ≤ ENNReal.ofReal (∫ X,U f X*U q X ∂μ) := by
    rw [←hIntEq,←lintegral_const_mul s hmD]
    apply lintegral_mono
    intro X
    change s * D X ≤ ENNReal.ofReal (U f X * U q X)
    rw [hScaled,hSplit X,mul_add]
    exact le_self_add
  have hFullTop := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFull
  have hFullReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFull
  rw [ENNReal.toReal_ofReal hIntPos] at hFullReal
  have hLeadFull : (s*(∫⁻ X,L X ∂μ)).toReal ≤ (s*(∫⁻ X,D X ∂μ)).toReal := by
    apply ENNReal.toReal_mono hFullTop
    apply mul_le_mul' le_rfl (lintegral_mono ?_)
    intro X
    rw [hSplit X]
    exact le_self_add
  have hUr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hTermTop,ENNReal.ofReal_ne_top⟩) hUp
  rw [ENNReal.toReal_ofReal hIntPos,ENNReal.toReal_add hTermTop ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (Cn+Co)*K*Q/(g : ℝ))] at hUr
  refine ⟨hmL,?_,hLeadFull,hFullReal⟩
  exact (sub_le_iff_le_add).mpr hUr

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
/-- The genuine original leading stratum and the full disjoint stratum
both converge to the product of the two printed area-normalized first
moments. The comparison uses the actual WP law on the same surface. -/
theorem original_leading_and_disjoint_pair_factorization
    (T : MulticurveTopology.{0,v,w,z} G H) (FH : FixedFrameHaarGeometry)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (f q : BorelWindowTest R j) (hf : ∀ x, 0 ≤ f.val x) (hq : ∀ x, 0 ≤ q.val x) :
    let μ m := wpProbability G (gs m) (ns m)
    let s m := ENNReal.ofReal (((physicalArea (gs m) (ns m))^2)⁻¹)
    let α (p : BorelWindowTest R j) := (lam/(2*Real.pi*(2+lam))) *
      fullPrintedPlanarFormula F lam R hR j hj p
    let L m := originalLeadingDisjointWindowSum (SB := SB) A hc
      (sourceCuspEquiv W0 (gs m) (ns m) (hs m)) (hs m) R R j j
      (fun x => ENNReal.ofReal (extendWindowTest f.val x))
      (fun x => ENNReal.ofReal (extendWindowTest q.val x))
    let D m := originalDisjointPairSum (SB := SB) A hc (hs m) R R j j
      (fun x => ENNReal.ofReal (extendWindowTest f.val x))
      (fun x => ENNReal.ofReal (extendWindowTest q.val x))
    Tendsto (fun m => (s m * ∫⁻ X,L m X ∂μ m).toReal) atTop (𝓝 (α f*α q)) ∧
      Tendsto (fun m => (s m * ∫⁻ X,D m X ∂μ m).toReal) atTop (𝓝 (α f*α q)) := by
  intro μ s α L D
  let Xs m := G.Moduli (gs m) (ns m) (fun _ => 0)
  let (m : ℕ) : IsProbabilityMeasure (μ m) := source_wp_probability (G := G) (gs m) (ns m) (hs m)
  let U (p : BorelWindowTest R j) m (X : Xs m) :=
    sourceSigned (A.model (gs m) (ns m) X) (hc (gs m) (ns m) X)
      (SB.regularity (gs m) (ns m) (hs m) X) R j (extendWindowTest p.val) /
      physicalArea (gs m) (ns m)
  have hMean (p : BorelWindowTest R j) : Tendsto (fun m => ∫ X,U p m X ∂μ m) atTop (𝓝 (α p)) :=
    actual_nonannular_printed_mean_areascale_tendsto W0 S0 F hF T
      gs ns hs hg lam hlam hd R hR j hj p
  obtain ⟨hmF,hvF⟩ := actual_nonnegative_nonannular_concentration W0 S0 F hF T FH
    gs ns hs hg lam hlam hd R hR j hj f hf
  obtain ⟨hmQ,hvQ⟩ := actual_nonnegative_nonannular_concentration W0 S0 F hF T FH
    gs ns hs hg lam hlam hd R hR j hj q hq
  let E m := ∫ X,U f m X*U q m X ∂μ m
  have hE : Tendsto E atTop (𝓝 (α f*α q)) :=
    mixed_integral_tendsto μ (U f) (U q) (α f) (α q) hmF hmQ (hMean f) (hMean q) hvF hvQ
  obtain ⟨C,_,hC⟩ := original_leading_pair_moment_comparison A hc R hR j hj f q hf hq
    W0 S0 T FH gs ns hs hg lam hlam hd
  have hsmall : Tendsto (fun m => C/(gs m : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    have hi : Tendsto (fun m => ((gs m : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hg)
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul C
  have hLower : Tendsto (fun m => E m-C/(gs m : ℝ)) atTop (𝓝 (α f*α q)) := by
    simpa only [sub_zero] using hE.sub hsmall
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hE
      (hC.mono fun _ h => h.2.1) (hC.mono fun _ h => h.2.2.1.trans h.2.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hE
      (hC.mono fun _ h => h.2.1.trans h.2.2.1) (hC.mono fun _ h => h.2.2.2)⟩

end PositiveDensity

end WP.V5.Stage1.OriginalLeadingPair
