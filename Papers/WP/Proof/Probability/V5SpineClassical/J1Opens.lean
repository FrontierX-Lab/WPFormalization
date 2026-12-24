import Papers.WP.Proof.Probability.V5SpineClassical.J1Metric
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Monoid
import Papers.WP.Proof.Probability.V5SpineStepPath.Measurability
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Left sampling on a uniform grid converges for the literal J1 metric.
A finite collection of cuts controls the oscillation of any càdlàg path.
Small increasing time changes align these cuts with their first grid
times. The endpoint at time one is sampled separately. -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace WP.Probability.SpineClassical
open SpineClassicalProposal SpineStepPath

/-- Close times which do not straddle any of these finitely many cuts
have uniformly close path values. -/
theorem exists_finite_cut_oscillation (p : Path) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset Time, ∃ δ > 0, ∀ u v : Time, dist u v < δ →
      (∀ c ∈ F, c ≤ u ↔ c ≤ v) → dist (p.val u) (p.val v) < ε := by
  classical
  have hhalf : 0 < ε/2 := by positivity
  have hLocal (c : Time) : ∃ r > 0, ∀ u ∈ Metric.ball c r, ∀ v ∈ Metric.ball c r,
      (c ≤ u ↔ c ≤ v) → dist (p.val u) (p.val v) < ε := by
    obtain ⟨rR,hrR,hR⟩ := Metric.continuousWithinAt_iff.mp (p.cadlag.isRightContinuous c) (ε/2) hhalf
    obtain ⟨l, hl⟩ := p.cadlag.tendsto_nhdsLT c
    obtain ⟨rL, hrL,hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl (ε/2) hhalf
    refine ⟨min rR rL, lt_min hrR hrL, fun u hu v hv hc => ?_⟩
    have hR' {t : Time} (ht : c ≤ t) (ht' : t ∈ Metric.ball c (min rR rL)) :
        dist (p.val t) (p.val c) < ε/2 := by
      rcases ht.eq_or_lt with htEq | htLt
      · rw [← htEq, dist_self]
        exact hhalf
      · exact hR htLt ((Metric.mem_ball.mp ht').trans_le (min_le_left _ _))
    by_cases hcu : c ≤ u
    · have h₂ := hR' (hc.mp hcu) hv
      have h₁ := hR' hcu hu
      have htri := dist_triangle (p.val u) (p.val c) (p.val v)
      rw [dist_comm (p.val c) (p.val v)] at htri
      linarith
    · have hcv : v < c := lt_of_not_ge (fun h => hcu (hc.mpr h))
      have h₁ := hL (x := u) (lt_of_not_ge hcu) ((Metric.mem_ball.mp hu).trans_le (min_le_right _ _))
      have h₂ := hL (x := v) hcv ((Metric.mem_ball.mp hv).trans_le (min_le_right _ _))
      have htri := dist_triangle (p.val u) l (p.val v)
      rw [dist_comm l (p.val v)] at htri
      linarith
  choose ρ hρ hlocal using hLocal
  let U (c : Time) := Metric.ball c (ρ c)
  have hU (c : Time) : IsOpen (U c) := Metric.isOpen_ball
  have hCover : (univ : Set Time) ⊆ ⋃ c, U c := by
    intro c _
    exact mem_iUnion.mpr ⟨c, Metric.mem_ball_self (hρ c)⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U hU hCover
  have hCover' : (univ : Set Time) ⊆ ⋃ c : ↥F, U c.val := by
    intro u hu
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hF hu)
    obtain ⟨hcF, huU⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨⟨c,hcF⟩,huU⟩
  obtain ⟨δ,hδ,hSub⟩ := lebesgue_number_lemma_of_metric isCompact_univ (fun c : ↥F => hU c.val) hCover'
  refine ⟨F,δ,hδ,fun u v huv hcuts => ?_⟩
  obtain ⟨c,hc⟩ := hSub u (mem_univ u)
  exact hlocal c.val u (hc (Metric.mem_ball_self hδ)) v
    (hc (by rwa [Metric.mem_ball, dist_comm])) (hcuts c.val c.property)


private def clockTent (r a : ℝ) (c : Time) (x : ℝ) : ℝ :=
  a/r * max 0 (r - |x - c.val|)

private lemma clockTent_nonneg (r a : ℝ) (hr : 0 < r) (ha : 0 ≤ a) (c : Time) (x : ℝ) :
    0 ≤ clockTent r a c x :=
  mul_nonneg (div_nonneg ha hr.le) (le_max_left _ _)

private lemma clockTent_zero_outside {r a : ℝ} {c : Time} {x : ℝ} (h : r ≤ |x - c.val|) :
    clockTent r a c x = 0 := by
  simp [clockTent, max_eq_left (sub_nonpos.mpr h)]

private lemma clockTent_interior {r a : ℝ} {c : Time} {x : ℝ} (h : 0 < clockTent r a c x) :
    |x - c.val| < r := by
  by_contra! hbad
  rw [clockTent_zero_outside hbad] at h
  exact lt_irrefl 0 h

private lemma clockTent_bound {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (c : Time) (x : ℝ) :
    clockTent r a c x ≤ a := by
  have hm : max 0 (r - |x - c.val|) ≤ r :=
    max_le hr.le (sub_le_self _ (abs_nonneg _))
  calc
    _ ≤ a/r*r := mul_le_mul_of_nonneg_left hm (div_nonneg ha hr.le)
    _ = a := div_mul_cancel₀ a hr.ne'

/-- Sum of finite piecewise linear tents centered at the selected clock times. -/
def nonnegativeTentSum (F : Finset Time) (r : ℝ) (a : Time → ℝ) (x : ℝ) : ℝ :=
  ∑ c ∈ F, clockTent r (a c) c x

/-- Nonnegative tents on disjoint supports preserve their individual
height and Lipschitz bounds. Their sum fixes the time interval endpoints. -/
theorem nonnegativeTentSum_bounds (F : Finset Time) (r k η : ℝ)
    (hr : 0 < r) (hk : 0 ≤ k) (hη : 0 ≤ η) (a : Time → ℝ)
    (hEdges : ∀ c ∈ F, r ≤ c.val ∧ r ≤ 1-c.val)
    (hSep : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → 2*r ≤ |c.val-d.val|)
    (hA : ∀ c ∈ F, 0 ≤ a c ∧ a c ≤ k*r ∧ a c ≤ η) :
    let S := nonnegativeTentSum F r a
    (∀ x, 0 ≤ S x ∧ S x ≤ η) ∧
      (∀ x y, |S x-S y| ≤ k*|x-y|) ∧
      (∀ c ∈ F, S c.val = a c) ∧ S 0 = 0 ∧ S 1 = 0 ∧ Continuous S := by
  classical
  let S := nonnegativeTentSum F r a
  have hNonneg (x : ℝ) : 0 ≤ S x :=
    Finset.sum_nonneg fun c hc => clockTent_nonneg r (a c) hr (hA c hc).1 c x
  have hOutside {x : ℝ} {c d : Time} (hc : c ∈ F) (hd : d ∈ F) (hne : d ≠ c)
      (hx : |x-c.val| < r) : clockTent r (a d) d x = 0 := by
    apply clockTent_zero_outside
    by_contra! hbad
    have hTri := abs_sub_le d.val x c.val
    rw [abs_sub_comm d.val x] at hTri
    linarith [hSep d hd c hc hne]
  have hSingle {x : ℝ} {c : Time} (hc : c ∈ F) (hx : |x-c.val| < r) :
      S x = clockTent r (a c) c x := by
    refine Finset.sum_eq_single c (fun d hd hdc => hOutside hc hd hdc hx) ?_
    exact fun h => (h hc).elim
  have hPoint (x : ℝ) : (∃ c ∈ F, S x = clockTent r (a c) c x) ∨ S x = 0 := by
    by_cases h : ∃ c ∈ F, 0 < clockTent r (a c) c x
    · obtain ⟨c,hc,hx⟩ := h
      exact Or.inl ⟨c,hc,hSingle hc (clockTent_interior hx)⟩
    · right
      refine Finset.sum_eq_zero fun c hc => le_antisymm ?_ (clockTent_nonneg r (a c) hr (hA c hc).1 c x)
      exact le_of_not_gt (fun hx => h ⟨c,hc,hx⟩)
  have hUpper (x : ℝ) : S x ≤ η := by
    rcases hPoint x with ⟨c,hc,hx⟩ | hx
    · rw [hx]
      exact (clockTent_bound hr (hA c hc).1 c x).trans (hA c hc).2.2
    · rwa [hx]
  have hOneTent (c : Time) (hc : c ∈ F) (x y : ℝ) :
      clockTent r (a c) c x ≤ clockTent r (a c) c y + k*|x-y| := by
    have hAbs := abs_sub_le y x c.val
    rw [abs_sub_comm y x] at hAbs
    have hClamp : max 0 (r-|x-c.val|) ≤ max 0 (r-|y-c.val|)+|x-y| := by
      apply max_le
      · positivity
      · linarith [le_max_right 0 (r-|y-c.val|)]
    have hCoeff : a c/r ≤ k := (div_le_iff₀ hr).mpr (hA c hc).2.1
    calc
      _ ≤ (a c/r)*(max 0 (r-|y-c.val|)+|x-y|) :=
        mul_le_mul_of_nonneg_left hClamp (div_nonneg (hA c hc).1 hr.le)
      _ = clockTent r (a c) c y + (a c/r)*|x-y| := by simp [clockTent,mul_add]
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hCoeff (abs_nonneg _)) _
  have hDir (x y : ℝ) : S x ≤ S y + k*|x-y| := by
    rcases hPoint x with ⟨c,hc,hx⟩ | hx
    · rw [hx]
      have hLift : clockTent r (a c) c y ≤ S y :=
        Finset.single_le_sum (f:=fun d => clockTent r (a d) d y)
          (fun d hd => clockTent_nonneg r (a d) hr (hA d hd).1 d y) hc
      exact (hOneTent c hc x y).trans (add_le_add_left hLift _)
    · rw [hx]
      exact add_nonneg (hNonneg _) (mul_nonneg hk (abs_nonneg _))
  have hAt (c : Time) (hc : c ∈ F) : S c.val = a c := by
    rw [hSingle hc (by simpa using hr)]
    simp [clockTent,max_eq_right hr.le,div_mul_cancel₀ _ hr.ne']
  have h0 : S 0 = 0 := by
    refine Finset.sum_eq_zero fun c hc => clockTent_zero_outside ?_
    rw [zero_sub,abs_neg,abs_of_nonneg c.property.1]
    exact (hEdges c hc).1
  have h1 : S 1 = 0 := by
    refine Finset.sum_eq_zero fun c hc => clockTent_zero_outside ?_
    rw [abs_of_nonneg (sub_nonneg.mpr c.property.2)]
    exact (hEdges c hc).2
  have hCont : Continuous S := by
    change Continuous fun x : ℝ => ∑ c ∈ F, a c/r * max 0 (r - |x-c.val|)
    fun_prop
  refine ⟨fun x => ⟨hNonneg x,hUpper x⟩,fun x y => ?_,hAt,h0,h1,hCont⟩
  have h' := hDir y x
  rw [abs_sub_comm y x] at h'
  exact abs_le.mpr ⟨by linarith,by linarith [hDir x y]⟩

/-- Move finitely many interior cut times uniformly slightly to the right. -/
private theorem finite_clock_shift_right (F : Finset Time) (offs : Time → ℝ) (r η : ℝ)
    (hr : 0 < r) (hη : 0 ≤ η)
    (hEdges : ∀ c ∈ F, r ≤ c.val ∧ r ≤ 1-c.val)
    (hSep : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → 2*r ≤ |c.val-d.val|)
    (hOff : ∀ c ∈ F, 0 ≤ offs c ∧ offs c ≤ r/2 ∧ offs c ≤ η) :
    ∃ τ : TimeChange, (∀ c ∈ F, (τ c).val = c.val + offs c) ∧
      ∀ x : Time, x.val ≤ (τ x).val ∧ (τ x).val - x.val ≤ η := by
  let shift := nonnegativeTentSum F r offs
  have hAmp (c : Time) (hc : c ∈ F) :
      0 ≤ offs c ∧ offs c ≤ (1/2)*r ∧ offs c ≤ η := by
    obtain ⟨hn,hr',hη'⟩ := hOff c hc
    exact ⟨hn,by linarith,hη'⟩
  obtain ⟨hBound,hL,hAt,h0,h1,hCont⟩ := nonnegativeTentSum_bounds F r (1/2) η
    hr (by norm_num) hη offs hEdges hSep hAmp
  let warp (x : ℝ) : ℝ := x + shift x
  have hStrict : StrictMono warp := by
    intro x y hxy
    have h := hL x y
    rw [abs_of_nonpos (sub_nonpos.mpr hxy.le)] at h
    have h' := (abs_le.mp h).2
    dsimp [warp,shift]
    linarith
  have hw0 : warp 0 = 0 := by
    change 0 + nonnegativeTentSum F r offs 0 = 0
    rw [h0,zero_add]
  have hw1 : warp 1 = 1 := by
    change 1 + nonnegativeTentSum F r offs 1 = 1
    rw [h1,add_zero]
  have hwCont : Continuous warp := continuous_id.add hCont
  let f (x : Time) : Time := ⟨warp x.val,
    ⟨by rw [← hw0]; exact hStrict.monotone x.property.1,
     by rw [← hw1]; exact hStrict.monotone x.property.2⟩⟩
  have hfStrict : StrictMono f := fun _ _ hxy => hStrict hxy
  have hfSurj : Function.Surjective f := by
    have hS : SurjOn warp (Icc 0 1) (Icc (warp 0) (warp 1)) :=
      hwCont.continuousOn.surjOn_Icc (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one)
    rw [hw0,hw1] at hS
    intro t
    obtain ⟨x,hx,he⟩ := hS t.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  refine ⟨hfStrict.orderIsoOfSurjective f hfSurj,?_,?_⟩
  · intro c hc
    change c.val+shift c.val = c.val+offs c
    rw [show shift c.val = offs c from hAt c hc]
  · intro x
    change x.val ≤ x.val+shift x.val ∧ x.val+shift x.val-x.val ≤ η
    exact ⟨by linarith [(hBound x.val).1],by linarith [(hBound x.val).2]⟩

def gridIndex (n : ℕ) (t : Time) : Fin (n+2) :=
  ⟨⌊((n+1 : ℕ) : ℝ) * t.val⌋₊, Nat.lt_succ_of_le
    (Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2))⟩

def gridTime (n : ℕ) (i : Fin (n+2)) : Time :=
  ⟨(i.val : ℝ) / ((n+1 : ℕ) : ℝ), ⟨by positivity, by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (↑(n+1 : ℕ) : ℝ))).mpr
    rw [one_mul]
    exact_mod_cast Nat.le_of_lt_succ i.isLt⟩⟩

private def extendGridValues {n : ℕ} (a : Fin (n+2) → ℝ) (k : ℕ) : ℝ :=
  a ⟨min k (n+1), Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma gridValues_cadlag {n : ℕ} (a : Fin (n+2) → ℝ) :
    IsCadlag (fun t : Time => a (gridIndex n t)) := by
  let a' := extendGridValues a
  let b (k : ℕ) := a' (k+1) - a' k
  let R : ℝ := Real.sqrt ((n+1 : ℕ) : ℝ)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hCD : IsCadlag (fun t : Time => a' 0 + R * stepValue n b t) := by
    convert (IsCadlag.const (c := a' 0)).add ((stepValue_cadlag n b).const_smul R) using 1
  convert hCD using 1
  funext t
  have he := stepValue_eq_scaledSum (fun i (_ : Unit) => b i) n () t
  rw [he]
  change a (gridIndex n t) = a' 0 + R *
    ((∑ i ∈ Finset.range (gridIndex n t).val, b i) / R)
  have hsum (k : ℕ) : (∑ i ∈ Finset.range k, b i) = a' k - a' 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [b, Nat.succ_eq_add_one]
      ring
  rw [hsum, mul_div_cancel₀ _ hR.ne']
  rw [add_comm (a' 0) _, sub_add_cancel]
  congr 1
  apply Fin.ext
  exact (min_eq_left (Nat.le_of_lt_succ (gridIndex n t).isLt)).symm

/-- The endpoint-retaining path with uniform grid values. -/
def uniformGridVectorPath (n : ℕ) (a : Fin (n+2) → ℝ) : Path :=
  ⟨fun t => a (gridIndex n t), gridValues_cadlag a⟩

lemma continuous_uniformGridVectorPath (n : ℕ) :
    Continuous (uniformGridVectorPath n) := by
  obtain ⟨m,hm,hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  have hEd (x y : Path) : edist x y = j1EDist x y := congrFun (congrFun hm x) y
  have hL : LipschitzWith 1 (uniformGridVectorPath n) := by
    apply LipschitzWith.of_edist_le
    intro a b
    rw [hEd]
    refine (iInf_le (fun τ => max (clockError τ)
      (matchingError (uniformGridVectorPath n a) (uniformGridVectorPath n b) τ))
        (OrderIso.refl Time)).trans ?_
    simp only [clockError, matchingError, OrderIso.refl_apply, edist_self, iSup_const, zero_max]
    exact iSup_le fun t => edist_le_pi_edist a b (gridIndex n t)
  exact hL.continuous

/-- Sampling the same path on the uniform grid. The last sample at time
one is included and therefore an endpoint jump is preserved. -/
def uniformGridPath (n : ℕ) (p : Path) : Path :=
  uniformGridVectorPath n (fun i => p.val (gridTime n i))

theorem uniformGridPath_val (n : ℕ) (p : Path) (t : Time) :
    (uniformGridPath n p).val t = p.val (gridTime n (gridIndex n t)) := rfl

private theorem measurable_uniformGridPath_to_borel (n : ℕ) :
    @Measurable Path Path inferInstance (borel Path) (uniformGridPath n) := by
  have hv : Measurable (fun p : Path => (fun i : Fin (n+2) => p.val (gridTime n i))) :=
    Measurable.of_eval fun _ =>
      (measurable_pi_apply _).comp (show Measurable Path.val from Measurable.of_comap_le le_rfl)
  let : MeasurableSpace Path := borel Path
  let : BorelSpace Path := ⟨rfl⟩
  exact (continuous_uniformGridVectorPath n).measurable.comp hv



private lemma finite_lowerBound {ι : Type*} (F : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ F, 0 < r i) : ∃ δ > 0, ∀ i ∈ F, δ ≤ r i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i F hi ih =>
    obtain ⟨δ,hδ,hF⟩ := ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
    have hi' := hr i (Finset.mem_insert_self i F)
    refine ⟨min (r i) δ, lt_min hi' hδ, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hF j hj)

/-- Interior cut times in a finite set have positive separation. -/
theorem exists_clock_separation (F : Finset Time)
    (hF : ∀ x ∈ F, 0 < x.val ∧ x.val < 1) :
    ∃ r > 0, (∀ x ∈ F, r ≤ x.val ∧ r ≤ 1-x.val) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2*r ≤ |x.val-y.val|) := by
  obtain ⟨rE,hrE,hE⟩ := finite_lowerBound F (fun x => min x.val (1-x.val))
    (fun x hx => lt_min (hF x hx).1 (sub_pos.mpr (hF x hx).2))
  let sep (p : Time × Time) : ℝ := if p.1=p.2 then 1 else |p.1.val-p.2.val|/2
  have hSepPos (p : Time × Time) : 0 < sep p := by
    by_cases h : p.1=p.2
    · simp [sep,h]
    · have hn : p.1.val-p.2.val ≠ 0 := sub_ne_zero.mpr (fun hv => h (Subtype.ext hv))
      simpa [sep,h] using div_pos (abs_pos.mpr hn) (by norm_num : (0:ℝ)<2)
  obtain ⟨rS,hrS,hS⟩ := finite_lowerBound (F ×ˢ F) sep (fun p _ => hSepPos p)
  refine ⟨min rE rS,lt_min hrE hrS,?_,?_⟩
  · intro x hx
    have h := (min_le_left rE rS).trans (hE x hx)
    exact le_min_iff.mp h
  · intro x hx y hy hxy
    have h := (min_le_right rE rS).trans (hS (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩))
    have h' : min rE rS ≤ |x.val-y.val|/2 := by simpa [sep,hxy] using h
    linarith

private def gridSnap (n : ℕ) (c : Time) : ℝ :=
  (⌈((n+1:ℕ):ℝ)*c.val⌉₊ : ℝ) / ((n+1:ℕ):ℝ)

private lemma gridSnap_bounds (n : ℕ) (c : Time) :
    c.val ≤ gridSnap n c ∧ gridSnap n c ≤ c.val + 1/((n+1:ℕ):ℝ) := by
  have hN : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have hNc : 0 ≤ ((n+1:ℕ):ℝ)*c.val := mul_nonneg hN.le c.property.1
  refine ⟨?_,?_⟩
  · apply (le_div_iff₀ hN).mpr
    simpa only [mul_comm] using Nat.le_ceil (((n+1:ℕ):ℝ)*c.val)
  · rw [gridSnap, div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
    simpa only [mul_comm] using (Nat.ceil_lt_add_one hNc).le

private lemma clock_retains_zero (τ : TimeChange) (c : Time) (hc : c.val = 0) :
    (τ c).val = 0 := by
  let z : Time := ⟨0, by norm_num⟩
  have h : c ≤ τ.symm z := by
    change c.val ≤ (τ.symm z).val
    exact hc ▸ (τ.symm z).property.1
  have h' : τ c ≤ z := by simpa only [OrderIso.apply_symm_apply] using τ.monotone h
  exact le_antisymm h' (τ c).property.1

private lemma clock_retains_one (τ : TimeChange) (c : Time) (hc : c.val = 1) :
    (τ c).val = 1 := by
  let o : Time := ⟨1, by norm_num⟩
  have h : τ.symm o ≤ c := by
    change (τ.symm o).val ≤ c.val
    exact hc ▸ (τ.symm o).property.2
  have h' : o ≤ τ c := by simpa only [OrderIso.apply_symm_apply] using τ.monotone h
  exact le_antisymm (τ c).property.2 h'

private lemma grid_locates_cut (n : ℕ) (τ : TimeChange) (c : Time)
    (hSnap : (τ c).val = gridSnap n c) (u : Time) :
    c ≤ u ↔ c ≤ gridTime n (gridIndex n (τ u)) := by
  let N : ℝ := ((n+1:ℕ):ℝ)
  let k : ℕ := ⌊N*(τ u).val⌋₊
  let m : ℕ := ⌈N*c.val⌉₊
  have hN : 0 < N := by dsimp [N]; positivity
  have hK : 0 ≤ N*(τ u).val := mul_nonneg hN.le (τ u).property.1
  change (τ c).val = (m : ℝ)/N at hSnap
  constructor
  · intro hcu
    have hτ : (τ c).val ≤ (τ u).val := τ.monotone hcu
    rw [hSnap, div_le_iff₀ hN, mul_comm] at hτ
    have hm : m ≤ k := (Nat.le_floor_iff hK).mpr hτ
    change c.val ≤ (k:ℝ)/N
    exact (gridSnap_bounds n c).1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm) hN.le)
  · intro hc
    change c.val ≤ (k:ℝ)/N at hc
    have hm : m ≤ k := Nat.ceil_le.mpr (by
      rw [le_div_iff₀ hN, mul_comm] at hc
      exact hc)
    have hGrid : (k : ℝ)/N ≤ (τ u).val := by
      apply (div_le_iff₀ hN).mpr
      rw [mul_comm]
      exact Nat.floor_le hK
    apply τ.le_iff_le.mp
    change (τ c).val ≤ (τ u).val
    rw [hSnap]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hm) hN.le).trans hGrid

private lemma gridTime_bounds (n : ℕ) (t : Time) :
    (gridTime n (gridIndex n t)).val ≤ t.val ∧
      t.val < (gridTime n (gridIndex n t)).val + 1/((n+1:ℕ):ℝ) := by
  let N : ℝ := ((n+1:ℕ):ℝ)
  let k : ℕ := ⌊N*t.val⌋₊
  have hN : 0 < N := by dsimp [N]; positivity
  change (k:ℝ)/N ≤ t.val ∧ t.val < (k:ℝ)/N+1/N
  refine ⟨?_,?_⟩
  · apply (div_le_iff₀ hN).mpr
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg hN.le t.property.1)
  · rw [← add_div, lt_div_iff₀ hN, mul_comm]
    exact Nat.lt_floor_add_one _

/-- Literal left sampling on progressively finer uniform grids converges
in the existing J1 topology, including the endpoint at time one. -/
theorem tendsto_uniformGridPath (p : Path) :
    Tendsto (fun n => uniformGridPath n p) atTop (𝓝 p) := by
  obtain ⟨m,hm,hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  have hd (x y : Path) : edist x y = j1EDist x y := congrFun (congrFun hm x) y
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hHalf : 0 < ε/2 := by positivity
  obtain ⟨F,δ,hδ,hOsc⟩ := exists_finite_cut_oscillation p (ε/2) hHalf
  let F' := F.filter (fun c : Time => 0 < c.val ∧ c.val < 1)
  obtain ⟨r,hr,hEdges,hSep⟩ := exists_clock_separation F'
    (fun c hc => (Finset.mem_filter.mp hc).2)
  let η (n : ℕ) := (1 : ℝ)/((n+1:ℕ):ℝ)
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [η,Nat.cast_add,Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hηlim.eventually_lt_const (show 0 < min (r/2) (min δ (ε/2)) from
      lt_min (by positivity) (lt_min hδ hHalf)))
  refine ⟨N, fun n hn => ?_⟩
  have hη (n : ℕ) : 0 ≤ η n := by dsimp [η]; positivity
  have hηr : η n ≤ r/2 := (hN n hn).le.trans (min_le_left _ _)
  have hηδ : η n < δ := (hN n hn).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηε : η n ≤ ε/2 := (hN n hn).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let offs (c : Time) := gridSnap n c - c.val
  have hOff (c : Time) (_hc : c ∈ F') : 0 ≤ offs c ∧ offs c ≤ r/2 ∧ offs c ≤ η n := by
    obtain ⟨h₁,h₂⟩ := gridSnap_bounds n c
    have hOffη : offs c ≤ η n := by dsimp [offs,η]; linarith
    exact ⟨sub_nonneg.mpr h₁,hOffη.trans hηr,hOffη⟩
  obtain ⟨τ,hτ,hC⟩ := finite_clock_shift_right F' offs r (η n) hr (hη n) hEdges hSep hOff
  have hSnap (c : Time) (hc : c ∈ F) : (τ c).val = gridSnap n c := by
    by_cases h : 0 < c.val ∧ c.val < 1
    · rw [hτ c (Finset.mem_filter.mpr ⟨hc,h⟩)]
      dsimp [offs]
      ring
    · have hEnd : c.val = 0 ∨ c.val = 1 := by
        by_contra! hn
        exact h ⟨lt_of_le_of_ne c.property.1 (Ne.symm hn.1),
          lt_of_le_of_ne c.property.2 hn.2⟩
      rcases hEnd with h₀ | h₁
      · rw [clock_retains_zero τ c h₀]
        simp [gridSnap,h₀]
      · rw [clock_retains_one τ c h₁]
        simp only [gridSnap, h₁, mul_one, Nat.ceil_natCast,
          div_self (by positivity : ((n+1:ℕ):ℝ) ≠ 0)]
  have hDist (u : Time) : dist u (gridTime n (gridIndex n (τ u))) < δ := by
    obtain ⟨h₁,h₂⟩ := gridTime_bounds n (τ u)
    obtain ⟨h₃,h₄⟩ := hC u
    change dist u.val (gridTime n (gridIndex n (τ u))).val < δ
    rw [Real.dist_eq, abs_lt]
    change (τ u).val < (gridTime n (gridIndex n (τ u))).val + η n at h₂
    exact ⟨by linarith,by linarith⟩
  have hEvery (u : Time) :
      dist ((uniformGridPath n p).val (τ u)) (p.val u) < ε/2 := by
    rw [uniformGridPath_val, dist_comm]
    exact hOsc u _ (hDist u) (fun c hc => grid_locates_cut n τ c (hSnap c hc) u)
  have hClock : clockError τ ≤ ENNReal.ofReal (ε/2) := by
    refine iSup_le fun u => ?_
    rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hC u).1)]
    exact ENNReal.ofReal_le_ofReal ((hC u).2.trans hηε)
  have hMatch : matchingError (uniformGridPath n p) p τ ≤ ENNReal.ofReal (ε/2) := by
    refine iSup_le fun u => ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hEvery u).le
  have hED : j1EDist (uniformGridPath n p) p ≤ ENNReal.ofReal (ε/2) :=
    (iInf_le (fun τ' => max (clockError τ') (matchingError (uniformGridPath n p) p τ')) τ).trans
      (max_le hClock hMatch)
  rw [← hd, edist_dist] at hED
  exact ((ENNReal.ofReal_le_ofReal_iff hHalf.le).mp hED).trans_lt (by linarith)

theorem classical_j1_opensMeasurable : OpensMeasurableSpace Path := by
  let m₀ : MeasurableSpace Path := inferInstance
  let m₁ : MeasurableSpace Path := borel Path
  have hMeas : @Measurable Path Path m₀ m₁ id := by
    obtain ⟨m,_hm,hmt⟩ := classical_j1_literal_metric
    let : MetricSpace Path := m.replaceTopology hmt.symm
    have hBorel : @BorelSpace Path inferInstance m₁ := ⟨rfl⟩
    exact @measurable_of_tendsto_metrizable Path Path m₀ inferInstance inferInstance m₁ hBorel
      uniformGridPath id measurable_uniformGridPath_to_borel (tendsto_pi_nhds.mpr tendsto_uniformGridPath)
  refine @OpensMeasurableSpace.mk Path inferInstance m₀ ?_
  have hLe : m₁.comap id ≤ m₀ := @Measurable.comap_le Path Path m₀ m₁ id hMeas
  simpa only [MeasurableSpace.comap_id] using hLe

private lemma isOpen_path_exceeds_on_window (a b c : ℝ) :
    IsOpen {p : Path | ∃ t : Time, a < t.val ∧ t.val < b ∧ c < p.val t} := by
  obtain ⟨m,hm,hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  have hd (x y : Path) : edist x y = j1EDist x y := congrFun (congrFun hm x) y
  apply Metric.isOpen_iff.mpr
  rintro p ⟨t,ha,hb,hc⟩
  let ε := min (t.val-a) (min (b-t.val) (p.val t-c))
  have hε : 0 < ε := lt_min (sub_pos.mpr ha) (lt_min (sub_pos.mpr hb) (sub_pos.mpr hc))
  refine ⟨ε,hε,?_⟩
  intro q hq
  have hJ : j1EDist q p < ENNReal.ofReal ε := by
    rw [← hd, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hq
  obtain ⟨τ,hτ⟩ := iInf_lt_iff.mp hJ
  have hClock : edist (τ t).val t.val < ENNReal.ofReal ε :=
    ((le_iSup (fun u : Time => edist (τ u).val u.val) t).trans
      (le_max_left (clockError τ) (matchingError q p τ))).trans_lt hτ
  have hMatch : edist (q.val (τ t)) (p.val t) < ENNReal.ofReal ε :=
    ((le_iSup (fun u : Time => edist (q.val (τ u)) (p.val u)) t).trans
      (le_max_right (clockError τ) (matchingError q p τ))).trans_lt hτ
  rw [edist_dist,Real.dist_eq] at hClock hMatch
  obtain ⟨hClockL,hClockR⟩ := abs_lt.mp ((ENNReal.ofReal_lt_ofReal_iff hε).mp hClock)
  have hMatchL := (abs_lt.mp ((ENNReal.ofReal_lt_ofReal_iff hε).mp hMatch)).1
  have hεa : ε ≤ t.val-a := min_le_left _ _
  have hεb : ε ≤ b-t.val := (min_le_right _ _).trans (min_le_left _ _)
  have hεc : ε ≤ p.val t-c := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨τ t,by linarith,by linarith,by linarith⟩

private lemma pathRange_bddAbove (p : Path) : BddAbove (range p.val) := by
  rw [← image_univ]
  exact (isBounded_image_of_isCadlag_of_isCompact p.cadlag isCompact_univ).bddAbove

private def windowSup (a b : ℝ) (p : Path) : ℝ :=
  sSup (p.val '' {t : Time | a < t.val ∧ t.val < b})

private lemma measurable_borel_windowSup (a b : ℝ)
    (h : ∃ t : Time, a < t.val ∧ t.val < b) :
    @Measurable Path ℝ (borel Path) inferInstance (windowSup a b) := by
  let : MeasurableSpace Path := borel Path
  let : BorelSpace Path := ⟨rfl⟩
  apply measurable_of_Ioi
  intro c
  rw [show windowSup a b ⁻¹' Ioi c = {p : Path | ∃ t : Time,
      a < t.val ∧ t.val < b ∧ c < p.val t} by
    ext p
    change c < windowSup a b p ↔ _
    constructor
    · intro hc
      by_contra! hnone
      obtain ⟨t,ht⟩ := h
      have himg : (p.val '' {u : Time | a < u.val ∧ u.val < b}).Nonempty :=
        ⟨p.val t,⟨t,ht,rfl⟩⟩
      exact not_le_of_gt hc (csSup_le himg (by
        rintro _ ⟨u,hu,rfl⟩
        exact le_of_not_gt (fun hp => hnone ⟨u,hu.1,hu.2,hp⟩)))
    · rintro ⟨t,ha,hb,hc⟩
      exact hc.trans_le (le_csSup ((pathRange_bddAbove p).mono (image_subset_range _ _))
        ⟨t,⟨ha,hb⟩,rfl⟩)]
  exact (isOpen_path_exceeds_on_window a b c).measurableSet

private lemma continuous_eval_at_one (t : Time) (ht : t.val = 1) :
    Continuous (fun p : Path => p.val t) := by
  obtain ⟨m,hm,hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  have hd (x y : Path) : edist x y = j1EDist x y := congrFun (congrFun hm x) y
  have hL : LipschitzWith 1 (fun p : Path => p.val t) := by
    apply LipschitzWith.of_edist_le
    intro x y
    rw [hd]
    apply le_iInf
    intro τ
    have hτ : τ t = t := Subtype.ext ((clock_retains_one τ t ht).trans ht.symm)
    have hPoint : edist (x.val (τ t)) (y.val t) ≤ matchingError x y τ :=
      le_iSup (fun u : Time => edist (x.val (τ u)) (y.val u)) t
    rw [hτ] at hPoint
    exact hPoint.trans (le_max_right _ _)
  exact hL.continuous

/-- Coordinate evaluation is Borel for the literal path topology. -/
theorem classical_j1_measurable_borel_eval (t : Time) :
    @Measurable Path ℝ (borel Path) inferInstance (fun p => p.val t) := by
  let : MeasurableSpace Path := borel Path
  let : BorelSpace Path := ⟨rfl⟩
  by_cases ht : t.val = 1
  · exact (continuous_eval_at_one t ht).measurable
  have hInterior := lt_of_le_of_ne t.property.2 ht
  let ρ (n : ℕ) := (1-t.val)/((n:ℝ)+2)
  have hρ (n : ℕ) : 0 < ρ n := div_pos (sub_pos.mpr hInterior) (by positivity)
  have hρmax (n : ℕ) : ρ n ≤ 1-t.val := by
    dsimp [ρ]
    exact div_le_self (sub_nonneg.mpr t.property.2) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul (1-t.val)
    simpa [ρ,Function.comp_def,div_eq_mul_inv,add_assoc,show (1+1 : ℝ) = 2 by norm_num] using h
  let U (n : ℕ) : Set Time := {s | t.val < s.val ∧ s.val < t.val+ρ n}
  let mid (n : ℕ) : Time := ⟨t.val+ρ n/2,
    ⟨by linarith [t.property.1,hρ n],by linarith [hρ n,hρmax n]⟩⟩
  have hMid (n : ℕ) : mid n ∈ U n := ⟨by dsimp [mid]; linarith [hρ n],by dsimp [mid]; linarith [hρ n]⟩
  have hT (p : Path) : Tendsto (fun n => windowSup t.val (t.val+ρ n) p) atTop (𝓝 (p.val t)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨δ,hδ,hLocal⟩ := (Metric.continuousWithinAt_iff.mp (p.cadlag.isRightContinuous t))
      (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hρlim.eventually_lt_const hδ)
    refine ⟨N,fun n hn => ?_⟩
    have hPoint (s : Time) (hs : s ∈ U n) : |p.val s-p.val t| < ε/2 := by
      have hdist : dist s t < δ := by
        change dist s.val t.val < δ
        rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hs.1)]
        linarith [hs.2,hN n hn]
      simpa only [Real.dist_eq] using hLocal (show s ∈ Ioi t from hs.1) hdist
    have hNonempty : (p.val '' U n).Nonempty := ⟨p.val (mid n),⟨mid n,hMid n,rfl⟩⟩
    have hUp : windowSup t.val (t.val+ρ n) p ≤ p.val t+ε/2 :=
      csSup_le hNonempty (by
        rintro _ ⟨s,hs,rfl⟩
        linarith [(abs_lt.mp (hPoint s hs)).2])
    have hDown : p.val t-ε/2 ≤ windowSup t.val (t.val+ρ n) p := by
      have hMid' : p.val (mid n) ≤ windowSup t.val (t.val+ρ n) p :=
        le_csSup ((pathRange_bddAbove p).mono (image_subset_range p.val (U n)))
        (show p.val (mid n) ∈ p.val '' U n from ⟨mid n,hMid n,rfl⟩)
      have hMid'' := (abs_lt.mp (hPoint (mid n) (hMid n))).1
      linarith
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith,by linarith⟩
  exact measurable_of_tendsto_metrizable (fun n => measurable_borel_windowSup t.val (t.val+ρ n)
    ⟨mid n,hMid n⟩) (tendsto_pi_nhds.mpr hT)

theorem classical_j1_borel : BorelSpace Path := by
  have hCoord : @Measurable Path (Time → ℝ) (borel Path) inferInstance Path.val := by
    let : MeasurableSpace Path := borel Path
    exact Measurable.of_eval classical_j1_measurable_borel_eval
  have hLe : (inferInstance : MeasurableSpace (Time → ℝ)).comap Path.val ≤ borel Path :=
    @Measurable.comap_le Path (Time → ℝ) (borel Path) inferInstance Path.val hCoord
  exact ⟨le_antisymm hLe classical_j1_opensMeasurable.borel_le⟩


/-- Rational vectors on uniform endpoint-retaining grids form a countable
dense family in the literal J1 topology. -/
theorem classical_j1_separable : TopologicalSpace.SeparableSpace Path := by
  obtain ⟨m,_hm,hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  let R := Σ n : ℕ, Fin (n+2) → ℚ
  let sample (q : R) : Path := uniformGridVectorPath q.1 (fun i => (q.2 i : ℝ))
  refine ⟨⟨range sample,countable_range _,?_⟩⟩
  intro p
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hhalf : 0<ε/2 := by positivity
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp (tendsto_uniformGridPath p) (ε/2) hhalf
  let v (i : Fin (n+2)) : ℝ := p.val (gridTime n i)
  have hv : dist (uniformGridVectorPath n v) p < ε/2 := hn n le_rfl
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp
    ((continuous_uniformGridVectorPath n).continuousAt (x := v)) (ε/2) hhalf
  have hRat (i : Fin (n+2)) : ∃ z : ℚ, dist (v i) (z : ℝ) < δ := by
    obtain ⟨w,⟨z,rfl⟩,hw⟩ := Metric.mem_closure_iff.mp (Rat.denseRange_cast (v i)) δ hδ
    exact ⟨z,hw⟩
  choose r hr using hRat
  let q : R := ⟨n,r⟩
  have hClose : dist (fun i => (r i : ℝ)) v < δ :=
    (dist_pi_lt_iff hδ).mpr (fun i => by simpa only [dist_comm] using hr i)
  have hPath : dist (sample q) (uniformGridVectorPath n v) < ε/2 := hNear hClose
  have hTri := dist_triangle p (uniformGridVectorPath n v) (sample q)
  rw [dist_comm p (uniformGridVectorPath n v),
    dist_comm (uniformGridVectorPath n v) (sample q)] at hTri
  exact ⟨sample q,mem_range_self q,by linarith⟩

theorem classical_j1_secondCountable : SecondCountableTopology Path := by
  obtain ⟨m,_hm,hmt⟩ := classical_j1_literal_metric
  let : MetricSpace Path := m.replaceTopology hmt.symm
  let : TopologicalSpace.SeparableSpace Path := classical_j1_separable
  exact UniformSpace.secondCountable_of_separable Path

/-- The only outstanding component of the original J1 classical facts is
complete metrizability for this exact topology. -/
theorem j1ClassicalFacts_iff_completelyMetrizable :
    J1ClassicalFacts ↔ TopologicalSpace.IsCompletelyMetrizableSpace Path := by
  constructor
  · intro h
    exact h.2.1.toIsCompletelyMetrizableSpace
  · intro h
    let : TopologicalSpace.SeparableSpace Path := classical_j1_separable
    let : TopologicalSpace.IsCompletelyMetrizableSpace Path := h
    exact ⟨classical_j1_borel,inferInstance,classical_j1_tendsto_iff⟩

end WP.Probability.SpineClassical
