import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource

/-! The original ordinary leaf ranks approximate their contour times,
including the extra mark for the distinguished cusp used by BC. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common CyclicReroot WP.V5.Brownian.BC.Geometry WPQStarClassCoupling

private theorem finite_contour_return_tags_nodup (t : FiniteTree) :
    (finiteContourEdgeVisits t).Nodup := by
  classical
  rw [List.nodup_iff_count]
  rintro ⟨p,b⟩
  have h : (fun q : List Bool×Bool => decide (q.1=p)) (p,b) = true := by simp
  rw [←List.count_filter (p:=fun q : List Bool×Bool => decide (q.1=p))
    (a:=(p,b)) (l:=finiteContourEdgeVisits t) h,finiteContourEdgeVisits_filter_actual_edge]
  by_cases hp : ValidAddress (.inl t) p
  · rw [ite_eq_left hp]
    cases b <;> simp
  · simp [hp]

/-- In the original cusp numbering there are `N+2` marks: the
`N+1` ordinary retained leaves and the extra distinguished origin.
Every retained leaf rank is within `(H+13)/(4N-2)` of its exact
ordinary arrival time, where `H` is the original contour stack height. -/
theorem actual_ordinary_leaf_time_le_full_cusp_rank_error
    (t : StrictFiniteTree 0) (i : Fin (t.val.1.numLeaves+1)) :
    let N := t.val.1.numLeaves
    let E := finiteContourEdgeVisits t.val
    let H := contourStackHeight (decode t.val.1 t.val.2)
    |(actualFiniteContourLeafTimes N t i:ℝ)-(i.val:ℝ)/((N:ℝ)+2)| ≤
      ((H:ℝ)+13)/(E.length:ℝ) := by
  intro N E H
  have hN : 0 < N := t.val.1.numLeaves_pos
  have hD : E.length = 4*N-2 := finiteContourEdgeVisits_length t.val
  have hD₀ : 0 < E.length := by omega
  have hD' : 0 < (E.length:ℝ) := Nat.cast_pos.mpr hD₀
  by_cases hi : i.val = 0
  · have hAddr : finitePhysicalLeafAddressAt t i = none := by
      simp [finitePhysicalLeafAddressAt,finitePhysicalLeafAddresses,hi]
    rw [actualFiniteContourLeafTimes,hAddr,finiteContourLeafVisitTime]
    change |(0:ℝ)-(i.val:ℝ)/((N:ℝ)+2)| ≤ _
    rw [hi]
    simp only [Nat.cast_zero,zero_div,sub_zero,abs_zero]
    positivity
  have hi' : 0 < i.val := Nat.pos_of_ne_zero hi
  obtain ⟨p,k,hAddr,hGet,hLo,hHi⟩ := finitePhysicalLeafAddressAt_contour_return_bounds t i hi'
  obtain ⟨v,_,hv⟩ := finitePhysicalLeafAddressAt_leaf t i
  have hp : ValidAddress (.inl t.val) p := by
    have he := v.property
    rw [hv,hAddr] at he
    exact he
  obtain ⟨j,hJ,hT⟩ := finiteContourLeafVisitTime_at_return_visit t.val p hp
  have hUnique : E.Nodup := finite_contour_return_tags_nodup t.val
  obtain ⟨hk,hkGet⟩ := List.getElem?_eq_some_iff.mp hGet
  have hEq : j.val = k := hUnique.eq_of_getElem_eq j.isLt hk (hJ.trans hkGet.symm)
  have hP : p ∈ contourAddresses (decode t.val.1 t.val.2) := by
    refine Finset.mem_image.mpr ⟨(p,false),List.mem_toFinset.mpr (List.mem_of_getElem? hGet),rfl⟩
  have hHeight : p.length ≤ H := (Nat.le_succ _).trans (Finset.le_sup (f:=fun p => p.length+1) hP)
  let y := (i.val:ℝ)/((N:ℝ)+2)
  have hy : 0 ≤ y := by dsimp only [y,N]; positivity
  have hy' : y ≤ 1 := by
    dsimp only [y]
    apply (div_le_one (by positivity)).mpr
    have hiN : i.val ≤ N := Nat.le_of_lt_succ i.isLt
    have hIR : (i.val:ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr hiN
    linarith only [hIR]
  have hDReal : (E.length:ℝ) = 4*(N:ℝ)-2 := by
    have hDAdd : E.length+2 = 4*N := by omega
    have hCast : (E.length:ℝ)+2 = 4*(N:ℝ) := by exact_mod_cast hDAdd
    linarith only [hCast]
  have hDy : (E.length:ℝ)*y = 4*(i.val:ℝ)-10*y := by
    rw [hDReal]
    dsimp only [y]
    field_simp
    ring
  have hLo' : (k:ℝ) ≤ 4*(i.val:ℝ)+(p.length:ℝ)+3 := by exact_mod_cast hLo
  have hHi' : 4*(i.val:ℝ) ≤ (k:ℝ)+(p.length:ℝ)+3 := by exact_mod_cast hHi
  have hAbs : |(k:ℝ)-4*(i.val:ℝ)| ≤ (p.length:ℝ)+3 :=
    abs_le.mpr ⟨by linarith only [hHi'],by linarith only [hLo']⟩
  have hBound : |(k:ℝ)-(E.length:ℝ)*y| ≤ (H:ℝ)+13 := by
    rw [hDy,show (k:ℝ)-(4*(i.val:ℝ)-10*y) = (k:ℝ)-4*(i.val:ℝ)+10*y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hy)]
    have hH : (p.length:ℝ) ≤ (H:ℝ) := Nat.cast_le.mpr hHeight
    linarith only [hAbs,hy',hH]
  change |(finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i):ℝ)-y| ≤ _
  rw [hAddr,hT,hEq]
  change |(k:ℝ)/(E.length:ℝ)-y| ≤ _
  rw [show (k:ℝ)/(E.length:ℝ)-y = ((k:ℝ)-(E.length:ℝ)*y)/(E.length:ℝ) by
    field_simp [hD'.ne'],abs_div,abs_of_pos hD']
  exact div_le_div_of_nonneg_right hBound hD'.le

/-- Uniformly over all genuine retained leaves, the ordinary contour
times have vanishing error from the full cusp ranks on the original
height-convergence sequence. -/
theorem eventually_actual_leaf_time_near_full_cusp_rank
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (C : C(I,ℝ))
    (hHeight : Tendsto (fun n => finiteNormalizedContourHeight (tree n).val) atTop (𝓝 C))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : Fin ((tree n).val.1.numLeaves+1),
      |(actualFiniteContourLeafTimes (tree n).val.1.numLeaves (tree n) i:ℝ)-
        (i.val:ℝ)/(((tree n).val.1.numLeaves:ℝ)+2)| < ε := by
  let N (n : ℕ) := (tree n).val.1.numLeaves
  let H (n : ℕ) := contourStackHeight (decode (tree n).val.1 (tree n).val.2)
  have hH : Tendsto (fun n => (H n:ℝ)/(N n:ℝ)) atTop (𝓝 0) :=
    tendsto_contourStackHeight_ratio_of_normalized_height (fun n => (tree n).val) hSize C hHeight
  have hInv : Tendsto (fun n => ((N n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hSize)
  have hN : Tendsto (fun n => ((H n:ℝ)+13)/(N n:ℝ)) atTop (𝓝 0) := by
    simpa only [add_div,div_eq_mul_inv,add_mul,mul_zero,add_zero] using hH.add (hInv.const_mul (13:ℝ))
  filter_upwards [hN.eventually (Iio_mem_nhds hε)] with n hn
  intro i
  let E := finiteContourEdgeVisits (tree n).val
  have hNP : 0 < N n := (tree n).val.1.numLeaves_pos
  have hED : E.length = 4*N n-2 := finiteContourEdgeVisits_length (tree n).val
  have hNE : N n ≤ E.length := by omega
  have hB := actual_ordinary_leaf_time_le_full_cusp_rank_error (tree n) i
  exact (hB.trans (div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr hNP) (Nat.cast_le.mpr hNE))).trans_lt hn

end WP.V5.Brownian.BC
