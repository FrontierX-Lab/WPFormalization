import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedPinchingClass
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedTraceMonotonicity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.InitialEulerProduct

/-! A uniform majorant for the exact retained marked Euler factors is
given by the original periods of the zero-waist surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Complex
open scoped MatrixGroups UpperHalfPlane NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.ModelZeta WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

private abbrev RetainedClass := {C : WordClass // Active 0 C}

private abbrev RetainedIndex := RetainedClass × ℕ

private def retainedLength (s : ℝ≥0) (c : RetainedClass) : ℝ :=
  classLength (s : ℝ) c.val

private theorem retained_length_at_zero_le (s : ℝ≥0) (c : RetainedClass) :
    retainedLength 0 c ≤ retainedLength s c := by
  let g := classWord c.val
  let v := |Matrix.trace (wordMatrix (s : ℝ) g).val|
  let u := |Matrix.trace (wordMatrix 0 g).val|
  have hTr : u ≤ v := by
    have h := sourceHom_abs_trace_monotone 2 (sourceParameter s) le_rfl (sourceParameter_le s) g
    simpa only [u,v,wordMatrix,sourceParameter,zero_div,Real.cosh_zero,mul_one] using h
  have hu : 2 < u := c.property.2
  have hv : 0 < v := zero_lt_two.trans (hu.trans_le hTr)
  unfold retainedLength classLength wordLength traceLength
  rw [NNReal.coe_zero]
  change 2 * Real.arcosh (u / 2) ≤ 2 * Real.arcosh (v / 2)
  exact mul_le_mul_of_nonneg_left
    ((Real.arcosh_le_arcosh (by positivity) (by positivity)).mpr
      (div_le_div_of_nonneg_right hTr (by norm_num))) (by norm_num)

private def endpointMarkedEquiv : Classes.Primitive (sourceGroup 0) × Bool ≃ RetainedClass :=
  let : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0
  (WP.Geometry.ActualOrientedPrimitive.twoSheetEquiv (sourceGroup 0)).trans (primitiveClassEquiv 0)

private theorem endpointMarkedEquiv_length (p : Classes.Primitive (sourceGroup 0) × Bool) :
    retainedLength 0 (endpointMarkedEquiv p) = Classes.length (sourceGroup 0) p.1 := by
  let : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0
  let o := WP.Geometry.ActualOrientedPrimitive.twoSheetEquiv (sourceGroup 0) p
  change classLength (↑(0 : ℝ≥0)) ((primitiveClassEquiv 0) o).val =
    Classes.length (sourceGroup 0) p.1
  have hl := primitiveClassEquiv_length 0 ((primitiveClassEquiv 0) o)
  rw [Equiv.symm_apply_apply] at hl
  rw [← hl]
  exact WP.Geometry.ActualOrientedPrimitive.length_twoSheetEquiv _ p.1 p.2

private theorem retained_endpoint_mass (a : ℝ) (ha : 1 < a) :
    Summable (fun c : RetainedClass => Real.exp (-a * retainedLength 0 c)) := by
  obtain ⟨U,_,hU,_,_,hMass⟩ := source_primitive_exponential_mass 0 a ha
  have h := (hMass 0 hU).1
  rw [← endpointMarkedEquiv.summable_iff]
  simp only [Function.comp_def,endpointMarkedEquiv_length]
  apply (summable_prod_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr
  refine ⟨fun p => (hasSum_fintype (fun _ : Bool =>
    Real.exp (-a * Classes.length (sourceGroup 0) p))).summable,?_⟩
  simp only [tsum_fintype,Fintype.sum_bool]
  exact h.add h

private theorem retained_majorant_summable (a l : ℝ) (ha : 1 < a) (hl : 0 < l) :
    Summable (fun i : RetainedIndex =>
      Real.exp (-a * retainedLength 0 i.1) * Real.exp (-l) ^ i.2) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-l)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  exact (retained_endpoint_mass a ha).mul_of_nonneg h
    (fun c => (Real.exp_pos (-a * retainedLength 0 c)).le)
    (fun j => pow_nonneg (Real.exp_pos (-l)).le j)

private def retainedFactor (i : RetainedIndex) (p : ℝ≥0 × ℂ) : ℂ :=
  waistBaseFactor (retainedLength p.1 i.1) i.2 p.2

def retainedEulerProduct (s : ℝ≥0) (z : ℂ) : ℂ :=
  ∏' i : RetainedIndex, retainedFactor i (s,z)

private theorem retained_exponential_bound (a l : ℝ) (ha : 0 ≤ a) (i : RetainedIndex)
    (p : ℝ≥0 × ℂ) (hp : a ≤ p.2.re) (hl : l ≤ retainedLength 0 i.1) :
    ‖Complex.exp (-((p.2 + (i.2 : ℂ)) * (retainedLength p.1 i.1 : ℂ)))‖ ≤
      Real.exp (-a * retainedLength 0 i.1) * Real.exp (-l) ^ i.2 := by
  rw [waist_exponential_norm,← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hLen := retained_length_at_zero_le p.1 i.1
  have hPos : 0 ≤ retainedLength p.1 i.1 :=
    (traceLength_pos (wordMatrix 0 (classWord i.1.val)) i.1.property.2).le.trans hLen
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hPos,
    mul_nonneg ha (sub_nonneg.mpr hLen),
    mul_nonneg (Nat.cast_nonneg i.2) (sub_nonneg.mpr (hl.trans hLen))]

private theorem retained_hasProdLocallyUniformlyOn (a : ℝ) (ha : 1 < a) :
    HasProdLocallyUniformlyOn retainedFactor (fun p => retainedEulerProduct p.1 p.2)
      {p : ℝ≥0 × ℂ | a < p.2.re} := by
  obtain ⟨l,hl,hBound⟩ := source_primitive_systole_pos 0
  have hl' (c : RetainedClass) : l ≤ retainedLength 0 c := by
    obtain ⟨p,rfl⟩ := endpointMarkedEquiv.surjective c
    rw [endpointMarkedEquiv_length]
    exact hBound p.1
  have hOpen : IsOpen {p : ℝ≥0 × ℂ | a < p.2.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  let f (i : RetainedIndex) (p : ℝ≥0 × ℂ) :=
    -Complex.exp (-((p.2 + (i.2 : ℂ)) * (retainedLength p.1 i.1 : ℂ)))
  have hTerm (i : RetainedIndex) : Continuous (f i) := by
    have hL : Continuous (fun p : ℝ≥0 × ℂ => (retainedLength p.1 i.1 : ℂ)) :=
      Complex.continuous_ofReal.comp ((marked_length_continuous (classWord i.1.val)).comp continuous_fst)
    exact (Complex.continuous_exp.comp (((continuous_snd.add continuous_const).mul hL).neg)).neg
  change HasProdLocallyUniformlyOn (fun i p => 1 + f i p) (fun p => ∏' i, (1 + f i p)) _
  exact Summable.hasProdLocallyUniformlyOn_one_add (f := f) hOpen
    (retained_majorant_summable a l ha hl)
    (Eventually.of_forall fun i p hp => by
      dsimp only [f]
      rw [norm_neg]
      exact retained_exponential_bound a l (le_trans zero_le_one ha.le) i p hp.le (hl' i.1))
    (fun i => (hTerm i).continuousOn)

/-- The product over exactly the retained original marked classes is
jointly continuous on the region of absolute convergence. -/
theorem retained_euler_continuous :
    ContinuousOn (fun p : ℝ≥0 × ℂ => retainedEulerProduct p.1 p.2) {p | 1 < p.2.re} := by
  intro p hp
  let a := (1 + p.2.re) / 2
  have ha : 1 < a := by dsimp [a]; change 1 < p.2.re at hp; linarith
  have hap : a < p.2.re := by dsimp [a]; change 1 < p.2.re at hp; linarith
  have hO : IsOpen {p : ℝ≥0 × ℂ | a < p.2.re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  have hConv := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (retained_hasProdLocallyUniformlyOn a ha)
  have hF (i : RetainedIndex) : Continuous (retainedFactor i) := by
    have hL : Continuous (fun p : ℝ≥0 × ℂ => (retainedLength p.1 i.1 : ℂ)) :=
      Complex.continuous_ofReal.comp ((marked_length_continuous (classWord i.1.val)).comp continuous_fst)
    exact continuous_const.sub (Complex.continuous_exp.comp
      (((continuous_snd.add continuous_const).mul hL).neg))
  have hC : ContinuousOn (fun p : ℝ≥0 × ℂ => retainedEulerProduct p.1 p.2)
      {p | a < p.2.re} := hConv.continuousOn
        (Frequently.of_forall fun A => (continuous_finsetProd A (fun i _ => hF i)).continuousOn)
  exact (hC.continuousAt (hO.mem_nhds hap)).continuousWithinAt

private abbrev ActiveClass (s : ℝ≥0) := {C : WordClass // Active (s : ℝ) C}

private def classFactor (s : ℝ≥0) (z : ℂ) (c : ActiveClass s) :=
  waistBaseProduct (classLength (s : ℝ) c.val) z

private theorem actual_euler_eq_marked_rows (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    actualEulerProduct s z = ∏' c : ActiveClass s, classFactor s z c := by
  rw [actual_euler_eq_oriented_product s z hz,← (primitiveClassEquiv s).symm.tprod_eq]
  apply tprod_congr
  intro c
  rw [classFactor,primitiveClassEquiv_length]

private theorem retained_factor_rows (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    retainedEulerProduct s z = ∏' c : RetainedClass, waistBaseProduct (retainedLength s c) z := by
  let a := (1 + z.re) / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have hz' : (s,z) ∈ {p : ℝ≥0 × ℂ | a < p.2.re} := by dsimp [a]; linarith
  have hm := ((retained_hasProdLocallyUniformlyOn a ha).hasProd hz').multipliable
  apply hm.tprod_prod'
  intro c
  have hActive : Active (s : ℝ) c.val := (marked_active_iff s c.val).mpr (Or.inl c.property)
  exact waist_base_multipliable _ (traceLength_pos _ hActive.2) z (lt_trans zero_lt_one hz)

private theorem retained_rows_multipliable (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    Multipliable (fun c : RetainedClass => waistBaseProduct (retainedLength s c) z) := by
  let a := (1 + z.re) / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have hz' : (s,z) ∈ {p : ℝ≥0 × ℂ | a < p.2.re} := by dsimp [a]; linarith
  have hOuter : HasProd (fun p : RetainedIndex => retainedFactor p (s,z))
      (retainedEulerProduct s z) := (retained_hasProdLocallyUniformlyOn a ha).hasProd hz'
  apply (hOuter.prod_fiberwise ?_).multipliable
  intro c
  have hActive : Active (s : ℝ) c.val := (marked_active_iff s c.val).mpr (Or.inl c.property)
  exact (waist_base_multipliable _ (traceLength_pos _ hActive.2) z (lt_trans zero_lt_one hz)).hasProd

private theorem pinching_not_retained (b : Bool) : ¬Active 0 (pinchingClass b) := by
  change ¬Active (↑(0 : ℝ≥0)) (pinchingClass b)
  rw [pinchingClass_active_iff]
  exact fun h => h rfl

private def separatedSumEquiv {X : Type*} (P Q : X → Prop) (a : Bool → X)
    (ha : Function.Injective a) (hP : ∀ b, P (a b)) (hQ : ∀ b, ¬ Q (a b))
    (hKeep : ∀ x, Q x → P x) (hCover : ∀ x, P x → Q x ∨ ∃ b, x = a b) :
    Bool ⊕ {x // Q x} ≃ {x // P x} := by
  let f : Bool ⊕ {x // Q x} → {x // P x}
    | .inl b => ⟨a b,hP b⟩
    | .inr c => ⟨c.val,hKeep c.val c.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    have hv := congrArg (Subtype.val : {x // P x} → X) h
    cases x with
    | inl b =>
      cases y with
      | inl d => exact congrArg Sum.inl (ha hv)
      | inr d =>
        change a b = d.val at hv
        exact (hQ b (hv.symm ▸ d.property)).elim
    | inr c =>
      cases y with
      | inl b =>
        change c.val = a b at hv
        exact (hQ b (hv ▸ c.property)).elim
      | inr d => exact congrArg Sum.inr (Subtype.ext hv)
  · intro c
    rcases hCover c.val c.property with h | ⟨b,hb⟩
    · exact ⟨.inr ⟨c.val,h⟩,rfl⟩
    · exact ⟨.inl b,Subtype.ext hb.symm⟩

private theorem separatedSumEquiv_inl_val {X : Type*} (P Q : X → Prop) (a : Bool → X)
    (ha : Function.Injective a) (hP : ∀ b, P (a b)) (hQ : ∀ b, ¬ Q (a b))
    (hKeep : ∀ x, Q x → P x) (hCover : ∀ x, P x → Q x ∨ ∃ b, x = a b) (b : Bool) :
    (separatedSumEquiv P Q a ha hP hQ hKeep hCover (Sum.inl b)).val = a b := rfl

private theorem separatedSumEquiv_inr_val {X : Type*} (P Q : X → Prop) (a : Bool → X)
    (ha : Function.Injective a) (hP : ∀ b, P (a b)) (hQ : ∀ b, ¬ Q (a b))
    (hKeep : ∀ x, Q x → P x) (hCover : ∀ x, P x → Q x ∨ ∃ b, x = a b) (c : {x // Q x}) :
    (separatedSumEquiv P Q a ha hP hQ hKeep hCover (Sum.inr c)).val = c.val := rfl

private theorem tprod_two_and_retained {X Y : Type*} (e : Bool ⊕ X ≃ Y)
    (f : Y → ℂ) (g : X → ℂ) (w : ℂ) (hg : Multipliable g)
    (hTwo : ∀ b, f (e (Sum.inl b)) = w) (hKeep : ∀ c, f (e (Sum.inr c)) = g c) :
    (∏' c, f c) = w ^ 2 * ∏' c, g c := by
  have hR : f ∘ e ∘ Sum.inr = g := funext hKeep
  have hS := Multipliable.tprod_sum (f := f ∘ e)
    (hasProd_fintype ((f ∘ e) ∘ Sum.inl)).multipliable
    (show Multipliable ((f ∘ e) ∘ Sum.inr) from hR.symm ▸ hg)
  calc
    _ = ∏' i, f (e i) := (e.tprod_eq f).symm
    _ = (∏' b : Bool, f (e (Sum.inl b))) * ∏' c, f (e (Sum.inr c)) := hS
    _ = _ := by
      congr 1
      · simp only [tprod_fintype,Fintype.prod_bool,hTwo,pow_two]
      · exact tprod_congr hKeep

private theorem tprod_separated_cover {X : Type*} (P Q : X → Prop) (a : Bool → X)
    (ha : Function.Injective a) (hP : ∀ b, P (a b)) (hQ : ∀ b, ¬ Q (a b))
    (hKeep : ∀ x, Q x → P x) (hCover : ∀ x, P x → Q x ∨ ∃ b, x = a b)
    (f : {x // P x} → ℂ) (g : {x // Q x} → ℂ) (w : ℂ) (hg : Multipliable g)
    (hTwo : ∀ b, f ⟨a b,hP b⟩ = w) (hRetain : ∀ c, f ⟨c.val,hKeep c.val c.property⟩ = g c) :
    (∏' c, f c) = w ^ 2 * ∏' c, g c := by
  let e := separatedSumEquiv P Q a ha hP hQ hKeep hCover
  refine tprod_two_and_retained e f g w hg ?_ ?_
  · intro b
    exact (congrArg f (Subtype.ext (separatedSumEquiv_inl_val P Q a ha hP hQ hKeep hCover b))).trans
      (hTwo b)
  · intro c
    exact (congrArg f (Subtype.ext (separatedSumEquiv_inr_val P Q a ha hP hQ hKeep hCover c))).trans
      (hRetain c)

private theorem actual_euler_edge_times_retained_zero (z : ℂ) (hz : 1 < z.re) :
    actualEulerProduct 0 z = sourceEdgeFactor 0 z * retainedEulerProduct 0 z := by
  rw [sourceEdgeFactor,ite_eq_left rfl,one_mul]
  exact (actual_euler_eq_marked_rows 0 z hz).trans (retained_factor_rows 0 z hz).symm

private theorem marked_rows_times_waist_square (s : ℝ≥0) (hs : s ≠ 0)
    (z : ℂ) (hz : 1 < z.re) :
    (∏' c : ActiveClass s, classFactor s z c) =
      (waistBaseProduct (s : ℝ) z) ^ 2 *
        ∏' c : RetainedClass, waistBaseProduct (retainedLength s c) z := by
  refine tprod_separated_cover (Active (s : ℝ)) (Active 0) pinchingClass pinchingClass_injective
    (fun b => (pinchingClass_active_iff s b).mpr hs) pinching_not_retained
    (fun c hc => (marked_active_iff s c).mpr (Or.inl hc))
    (fun c hc => ((marked_active_iff s c).mp hc).imp id And.right)
    (classFactor s z) (fun c : RetainedClass => waistBaseProduct (retainedLength s c) z)
    (waistBaseProduct (s : ℝ) z) (retained_rows_multipliable s z hz) ?_ ?_
  · intro b
    rw [classFactor,pinchingClass_length]
  · intro c
    rfl

private theorem actual_euler_edge_times_retained (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    actualEulerProduct s z = sourceEdgeFactor s z * retainedEulerProduct s z := by
  by_cases hs : s = 0
  · subst s
    exact actual_euler_edge_times_retained_zero z hz
  have h₀ : (0 : ℝ) < (s : ℝ) :=
    lt_of_le_of_ne s.property (fun he => hs (Subtype.ext he.symm))
  have hD : sourceEdgeFactor s z = (waistBaseProduct (s : ℝ) z) ^ 2 := by
    rw [sourceEdgeFactor,ite_eq_right hs]
    exact waist_factor_eq_square _ h₀ _ (lt_trans zero_lt_one hz)
  calc
    _ = ∏' c : ActiveClass s, classFactor s z c := actual_euler_eq_marked_rows s z hz
    _ = (waistBaseProduct (s : ℝ) z) ^ 2 *
        ∏' c : RetainedClass, waistBaseProduct (retainedLength s c) z :=
      marked_rows_times_waist_square s hs z hz
    _ = (waistBaseProduct (s : ℝ) z) ^ 2 * retainedEulerProduct s z :=
      congrArg (fun t : ℂ => (waistBaseProduct (s : ℝ) z) ^ 2 * t)
        (retained_factor_rows s z hz).symm
    _ = _ := congrArg (fun t : ℂ => t * retainedEulerProduct s z) hD.symm

/-- Joint continuity on the initial half-plane of the same normalization
used by the frozen pinching target, including at the zero-waist endpoint. -/
theorem actual_normalized_initial_euler_continuous :
    ContinuousOn (fun p : ℝ≥0 × ℂ => actualEulerProduct p.1 p.2 / sourceEdgeFactor p.1 p.2)
      {p | 1 < p.2.re} := by
  apply retained_euler_continuous.congr
  intro p hp
  have hz : 1 < p.2.re := hp
  have hNZ : sourceEdgeFactor p.1 p.2 ≠ 0 := by
    by_cases hs : p.1 = 0
    · simp [sourceEdgeFactor,hs]
    · rw [sourceEdgeFactor,ite_eq_right hs]
      exact waist_factor_ne_zero _
        (lt_of_le_of_ne p.1.property (fun he => hs (Subtype.ext he.symm))) _ (lt_trans zero_lt_one hz)
  change actualEulerProduct p.1 p.2 / sourceEdgeFactor p.1 p.2 = retainedEulerProduct p.1 p.2
  rw [actual_euler_edge_times_retained _ _ hz]
  exact mul_div_cancel_left₀ _ hNZ

end WP.V5.Spectral.SchulzeExact
