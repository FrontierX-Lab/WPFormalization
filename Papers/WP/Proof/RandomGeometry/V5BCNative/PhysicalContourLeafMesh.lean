import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The original nearest-leaf time mesh follows from the same contour height. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Filter Metric MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CyclicReroot FirstCut HeadBlob WPQStarClassCoupling

private theorem treeAfter_reaches_leaf (T : AngleTree) :
    ∃ q : List Bool, treeAfter T q = some .nil := by
  induction T with
  | nil => exact ⟨[],rfl⟩
  | node a L R ihL ihR =>
    obtain ⟨q,hq⟩ := ihL
    exact ⟨false :: q,hq⟩

/-- A discrete window longer than four stack heights contains a genuine
leaf return visit on the original DFS. -/
theorem contourWindow_contains_leaf_return (T : AngleTree) {a b : ℕ}
    (hb : b ≤ (contourEdgeVisits T).length) (hSize : 4 * contourStackHeight T < b-a) :
    ∃ q : List Bool, treeAfter T q = some .nil ∧
        a ≤ (contourEdgeVisits T).idxOf (q,false) ∧
        (contourEdgeVisits T).idxOf (q,false) < b := by
  have hCount := contourCompleteAddresses_card_lower T (a:=a) hb
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (contourCompleteAddresses T a b).card by omega)
  obtain ⟨hp,hpIn,hpOut⟩ := Finset.mem_filter.mp hp
  obtain ⟨U,hU⟩ := Option.isSome_iff_exists.mp ((mem_contourAddresses_iff T p).mp hp)
  obtain ⟨q,hq⟩ := treeAfter_reaches_leaf U
  have hLeaf : treeAfter T (p++q) = some .nil := by
    change (p++q).foldl (fun o b => o.bind (treeChild b)) (some T) = _
    rw [List.foldl_append]
    change q.foldl (fun o b => o.bind (treeChild b)) (treeAfter T p) = _
    rw [hU]
    exact hq
  have hVisit : p++q ∈ contourAddresses T := by
    rw [mem_contourAddresses_iff,hLeaf]
    rfl
  let k := (contourEdgeVisits T).idxOf (p++q,false)
  have hAt : (contourEdgeVisits T)[k]? = some (p++q,false) := by
    rw [List.getElem?_eq_getElem (contourIdxOf_lt hVisit false)]
    exact congrArg some (List.getElem_idxOf (contourIdxOf_lt hVisit false))
  have hk := (contourEdgeVisits_subtree_indices hU hAt).mpr ⟨q,rfl⟩
  exact ⟨p++q,hLeaf,hpIn.trans hk.1,hk.2.trans_lt hpOut⟩

/-- A deterministic mesh of the actual finite leaf times of (75), using
the exact original visit duration on the same strict tree. -/
def finiteContourLeafMesh (t : FiniteTree) : ℝ :=
  (4*(contourStackHeight (decode t.1 t.2):ℝ)+2) / (finiteContourEdgeVisits t).length

theorem measurable_finiteContourLeafMesh : Measurable finiteContourLeafMesh := by
  let : MeasurableSpace C(I,ℝ) := borel C(I,ℝ)
  let : BorelSpace C(I,ℝ) := ⟨rfl⟩
  have hCount : Measurable (fun t : FiniteTree => (t.1.numLeaves:ℝ)) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro u
    change Measurable (fun _ : Coordinates u => (u.numLeaves:ℝ))
    exact measurable_const
  have hSize : Measurable (fun t : FiniteTree => Real.sqrt ((t.1.numLeaves:ℝ)+1)) :=
    Real.continuous_sqrt.measurable.comp (hCount.add_const 1)
  have hNorm : Measurable (fun t : FiniteTree => ‖finiteNormalizedContourHeight t‖) :=
    continuous_norm.measurable.comp measurable_finiteNormalizedContourHeight
  have hH : Measurable (fun t : FiniteTree => (contourStackHeight (decode t.1 t.2):ℝ)) := by
    have hEq (t : FiniteTree) : (contourStackHeight (decode t.1 t.2):ℝ) =
        ‖finiteNormalizedContourHeight t‖ * Real.sqrt ((t.1.numLeaves:ℝ)+1) := by
      rw [norm_finiteNormalizedContourHeight,div_mul_cancel₀ _ (by positivity)]
    simp_rw [hEq]
    exact hNorm.mul hSize
  have hD : Measurable (fun t : FiniteTree => ((finiteContourEdgeVisits t).length:ℝ)) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro u
    simp only [finiteContourEdgeVisits_length]
    change Measurable (fun _ : Coordinates u => ((4*u.numLeaves-2:ℕ):ℝ))
    exact measurable_const
  exact ((hH.const_mul 4).add_const 2).div hD

/-- Every actual normalized contour time has a literal physical leaf
within the deterministic mesh. -/
theorem actualFiniteContourLeafTimes_mesh (t : StrictFiniteTree 0) (s : I) :
    ∃ i : Fin (t.val.1.numLeaves+1),
      |(s:ℝ) - actualFiniteContourLeafTimes t.val.1.numLeaves t i| ≤
        finiteContourLeafMesh t.val := by
  let T := decode t.val.1 t.val.2
  let D := (finiteContourEdgeVisits t.val).length
  let H := contourStackHeight T
  let K := 4*H+1
  have hD : 0 < D := by
    change 0 < (finiteContourEdgeVisits t.val).length
    rw [finiteContourEdgeVisits_length]
    have := t.val.1.numLeaves_pos
    omega
  have hDR : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hMesh : finiteContourLeafMesh t.val = ((K:ℝ)+1)/(D:ℝ) := by
    unfold finiteContourLeafMesh
    change (4*(H:ℝ)+2)/(D:ℝ) = _
    congr 1
    norm_num [K]
    ring
  rw [hMesh]
  by_cases hLong : K ≤ D
  · let x := (s:ℝ)*(D:ℝ)
    let k := ⌊x⌋₊
    have hX₀ : (k:ℝ) ≤ x := Nat.floor_le (mul_nonneg s.property.1 hDR.le)
    have hX₁ : x < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hkD : k ≤ D := Nat.cast_le.mp (hX₀.trans
      (mul_le_of_le_one_left hDR.le s.property.2))
    let a := min k (D-K)
    let b := a+K
    have ha : a ≤ k := min_le_left _ _
    have hb : b ≤ D := by
      have h := min_le_right k (D-K)
      omega
    have hkb : k ≤ b := by
      change k ≤ min k (D-K)+K
      omega
    have hWindow : 4*contourStackHeight T < b-a := by
      change 4*H < a+K-a
      omega
    obtain ⟨q,hq,hq₀,hq₁⟩ := contourWindow_contains_leaf_return T hb hWindow
    let r := (contourEdgeVisits T).idxOf (q,false)
    have hValid : ValidAddress (.inl t.val) q := by
      change (traceFrom (.inl t.val) (.finite T,0) q).isSome
      rw [traceFrom_finite_isSome,hq]
      rfl
    let v := addressVertex (.inl t.val) q hValid
    have hv : IsLeaf (.inl t.val) v := by
      change (trace (.inl t.val) q).bind (fun p => nodeAngles (.inl t.val) p.1) = none
      rw [nodeAngles_projectTraceTree,projectTraceTree_trace,hq]
      rfl
    obtain ⟨i,hi⟩ := finitePhysicalLeafAddressAt_surj t v hv
    refine ⟨i,?_⟩
    unfold actualFiniteContourLeafTimes
    rw [hi]
    change |(s:ℝ)-(r:ℝ)/(D:ℝ)| ≤ ((K:ℝ)+1)/(D:ℝ)
    rw [show (s:ℝ) = x/(D:ℝ) from (mul_div_cancel_right₀ _ hDR.ne').symm,
      div_sub_div_same,abs_div,abs_of_pos hDR]
    apply (div_le_div_iff_of_pos_right hDR).mpr
    rw [abs_le]
    have h₀ : (a:ℝ) ≤ k := Nat.cast_le.mpr ha
    have h₁ : (k:ℝ) ≤ b := Nat.cast_le.mpr hkb
    have h₂ : (a:ℝ) ≤ r := Nat.cast_le.mpr hq₀
    have h₃ : (r:ℝ) ≤ b := Nat.cast_le.mpr hq₁.le
    have h₄ : (b:ℝ) = (a:ℝ)+(K:ℝ) := Nat.cast_add _ _
    constructor <;> linarith only [h₀,h₁,h₂,h₃,h₄,hX₀,hX₁]
  · have hUnit : |(s:ℝ)-actualFiniteContourLeafTimes t.val.1.numLeaves t 0| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith only [s.property.1,(actualFiniteContourLeafTimes t.val.1.numLeaves t 0).property.2]
      · linarith only [s.property.2,(actualFiniteContourLeafTimes t.val.1.numLeaves t 0).property.1]
    refine ⟨0,hUnit.trans ?_⟩
    apply (le_div_iff₀ hDR).mpr
    have hk : (D:ℝ) ≤ K := Nat.cast_le.mpr (le_of_not_ge hLong)
    linarith only [hk]

/-- The same original height-process limit in (68) makes the genuine
nearest-leaf mesh vanish in (75). -/
theorem tendsto_finiteContourLeafMesh_of_normalized_height (t : ℕ → FiniteTree)
    (hSize : Tendsto (fun n => (t n).1.numLeaves) atTop atTop) (C : C(I,ℝ))
    (hHeight : Tendsto (fun n => finiteNormalizedContourHeight (t n)) atTop (𝓝 C)) :
    Tendsto (fun n => finiteContourLeafMesh (t n)) atTop (𝓝 0) := by
  let N (n : ℕ) := ((t n).1.numLeaves:ℝ)
  let H (n : ℕ) := (contourStackHeight (decode (t n).1 (t n).2):ℝ)
  have hRatio := tendsto_contourStackHeight_ratio_of_normalized_height t hSize C hHeight
  have hInv : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hSize)
  have hUpper : Tendsto (fun n => 2*(H n/N n)+(N n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hRatio.const_mul (2:ℝ)).add hInv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
  · intro n
    unfold finiteContourLeafMesh
    positivity
  · intro n
    have hN : 0 < N n := Nat.cast_pos.mpr (t n).1.numLeaves_pos
    have hD : (2:ℝ)*N n ≤ ((finiteContourEdgeVisits (t n)).length:ℝ) := by
      rw [finiteContourEdgeVisits_length]
      have hq : 2*(t n).1.numLeaves ≤ 4*(t n).1.numLeaves-2 := by
        have := (t n).1.numLeaves_pos
        omega
      change (2:ℝ)*((t n).1.numLeaves:ℝ) ≤ ↑(4*(t n).1.numLeaves-2)
      exact_mod_cast hq
    calc
      finiteContourLeafMesh (t n) ≤ (4*H n+2)/(2*N n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD
      _ = _ := by
        field_simp [hN.ne']
        ring

/-- Under the original height coupling, the true finite leaf mesh converges
in probability on the same coupled measure. -/
theorem tendsto_finiteContourLeafMesh_measure_of_normalized_height
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (t : ℕ → Ω → FiniteTree) (hTree : ∀ n, Measurable (t n)) (C : Ω → C(I,ℝ))
    (hSize : ∀ᵐ ω ∂Q, Tendsto (fun n => (t n ω).1.numLeaves) atTop atTop)
    (hHeight : ∀ᵐ ω ∂Q,
      Tendsto (fun n => finiteNormalizedContourHeight (t n ω)) atTop (𝓝 (C ω)))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => Q {ω | ε ≤ finiteContourLeafMesh (t n ω)}) atTop (𝓝 0) := by
  have hEdist (n : ℕ) : Measurable (fun ω => edist (finiteContourLeafMesh (t n ω)) 0) :=
    (measurable_finiteContourLeafMesh.comp (hTree n)).edist measurable_const
  have hError : TendstoInMeasure Q (fun n ω => finiteContourLeafMesh (t n ω)) atTop
      (fun _ => (0:ℝ)) := by
    apply tendstoInMeasure_of_tendsto_ae_of_measurable_edist hEdist
    filter_upwards [hSize,hHeight] with ω hω hC
    exact tendsto_finiteContourLeafMesh_of_normalized_height (fun n => t n ω) hω (C ω) hC
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hError (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  change ENNReal.ofReal ε ≤ edist (finiteContourLeafMesh (t n ω)) (0:ℝ)
  rw [edist_dist,Real.dist_eq,sub_zero,abs_of_nonneg]
  · exact ENNReal.ofReal_le_ofReal hω
  · unfold finiteContourLeafMesh
    positivity

end WP.V5.Brownian.BC
