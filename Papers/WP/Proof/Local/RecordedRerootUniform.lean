import Papers.WP.Proof.Local.RecordedRerootClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalLeafDeparturePhase

/-! A uniform estimate on compact sets of retained heights compares the
actual planar leaf clock to an independent continuous rerooting phase. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot CyclicReroot FiniteForestCoding WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.TangentCoding WP.V5.Brownian.MeasuredReroot

private theorem rootClosed : IsClosed rootedUnitContourLifetimes := by
  have hN : IsClosed {e : C(ℝ, ℝ) | ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x} := by
    have hEq : {e : C(ℝ, ℝ) | ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e x} =
        ⋂ x : I, {e : C(ℝ, ℝ) | 0 ≤ e x} := by
      ext e
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [hEq]
    exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
  exact (isClosed_eq (continuous_eval_const (0 : ℝ)) continuous_const).inter
    ((isClosed_eq (continuous_eval_const (1 : ℝ)) continuous_const).inter hN)

private theorem rooted_modulus (K : Set C(I, ℝ)) (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : FiniteTree), finiteNormalizedContourHeight t ∈ K →
      ∀ r u s w : I, dist r u < δ → dist s w < δ →
      dist (physicalReroot r (finiteNormalizedContourHeight t) s)
        (physicalReroot u (finiteNormalizedContourHeight t) w) < a := by
  let L := K ∩ radialScale ⁻¹' rootedUnitContourLifetimes
  have hL : IsCompact L := hK.inter_right (rootClosed.preimage continuous_radialScale)
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let g (z : (I × I) × L) : ↥rootedUnitContourLifetimes :=
    ⟨radialScale z.2.val,z.2.property.2⟩
  have hg : Continuous g :=
    (continuous_radialScale.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let f (z : (I × I) × L) := physicalReroot z.1.1 z.2.val z.1.2
  have hf : Continuous f := continuous_eval.comp ((continuous_physicalScale.comp
    (continuous_recodeUnitContourLifetime_rooted.comp
      ((continuous_fst.comp continuous_fst).prodMk hg))).prodMk
        (continuous_snd.comp continuous_fst))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) a ha
  refine ⟨δ,hδ,fun t ht r u s w hr hs => ?_⟩
  let e : L := ⟨_,ht,radialScale_rooted t⟩
  exact h (a := ((r,s),e)) (b := ((u,w),e)) (by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    exact max_lt (max_lt hr hs) hδ)

private theorem normalized_depth (t : FiniteTree) (i : LeafNodeIndex t.1) :
    ((nodeAddress t.1 (embedLeafNode t.1 i)).length : ℝ) ≤
      ‖finiteNormalizedContourHeight t‖ * Real.sqrt ((t.1.numLeaves : ℝ)+1) := by
  let p := nodeAddress t.1 (embedLeafNode t.1 i)
  have hp : p ∈ contourAddresses (decode t.1 t.2) :=
    (mem_contourAddresses_iff _ _).mpr (Option.isSome_iff_exists.mpr
      ⟨_,treeAfter_decode_embedLeafNode _ _ _⟩)
  have h : p.length+1 ≤ contourStackHeight (decode t.1 t.2) :=
    Finset.le_sup (f := fun q => q.length+1) hp
  rw [norm_finiteNormalizedContourHeight,div_mul_cancel₀ _ (by positivity)]
  exact Nat.cast_le.mpr ((Nat.le_succ _).trans h)

private theorem clock_bounds (C δ a : ℝ) (hδ : 0 < δ) (ha : 0 < a) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      (Real.sqrt ((m : ℝ)+1))⁻¹ < a ∧
      (m : ℝ)⁻¹ < δ ∧
      (C * Real.sqrt ((m : ℝ)+1) + 3) / m + (m : ℝ)⁻¹ < δ := by
  have hN : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun m : ℕ => Real.sqrt ((m : ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 hN)
  have hI := tendsto_inv_atTop_zero.comp hS
  have hJ := tendsto_inv_atTop_zero.comp hN
  have hL : Tendsto (fun m : ℕ => (2 * |C|) * (Real.sqrt ((m : ℝ)+1))⁻¹ +
      4 * (m : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (hI.const_mul (2 * |C|)).add (hJ.const_mul (4 : ℝ))
  apply eventually_atTop.mp
  filter_upwards [hI.eventually_lt_const ha,hJ.eventually_lt_const hδ,
    hL.eventually_lt_const hδ,eventually_ge_atTop 1] with m hm hj hl hp
  refine ⟨hm,hj,lt_of_le_of_lt ?_ hl⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hp
  have hs : 0 < Real.sqrt ((m : ℝ)+1) := by positivity
  have hm0 : (0 : ℝ) < m := by linarith
  have haux : C * Real.sqrt ((m : ℝ)+1) / m ≤
      2 * |C| * (Real.sqrt ((m : ℝ)+1))⁻¹ := by
    rw [← div_eq_mul_inv,div_le_div_iff₀ hm0 hs,mul_assoc,← sq,Real.sq_sqrt (by positivity)]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (by
      nlinarith [abs_nonneg C])
  rw [add_div,div_eq_mul_inv (3 : ℝ)]
  linarith only [haux]

private theorem leaf_phase (t : FiniteTree) (i : LeafNodeIndex t.1)
    (u : I) (hu : |(u : ℝ) - ((leafNodeOrder t.1 i).val : ℝ) / t.1.numLeaves| ≤
      (t.1.numLeaves : ℝ)⁻¹) (C : ℝ) (hC : ‖finiteNormalizedContourHeight t‖ ≤ C) :
    ∃ r : PhysicalContourRank t,
      afterLeafSuccessorsVertices t.1 ((leafNodeOrder t.1 i).val+1)
        (physicalContourIndexedDart t r).1 = .inl () ∧
      dist (contourGridPhase r) u ≤
        (C * Real.sqrt ((t.1.numLeaves : ℝ)+1) + 3) / t.1.numLeaves + (t.1.numLeaves : ℝ)⁻¹ := by
  obtain ⟨r,_,hr,hd⟩ := actualNonrootLeaf_departure_phase t i
  refine ⟨r,?_,?_⟩
  · have hE : (leafOrder t.1 (.inr i)).val = (leafNodeOrder t.1 i).val+1 := by
      change 1 + _ = _
      omega
    rwa [← hE]
  · have hm := t.1.numLeaves_pos
    have hD : (t.1.numLeaves : ℝ) ≤ (finiteContourEdgeVisits t).length := by
      rw [finiteContourEdgeVisits_length]
      exact_mod_cast (show t.1.numLeaves ≤ 4 * t.1.numLeaves - 2 by omega)
    have hn := (normalized_depth t i).trans (mul_le_mul_of_nonneg_right hC
      (Real.sqrt_nonneg _))
    rw [Subtype.dist_eq,Real.dist_eq]
    exact (abs_sub_le _ _ _).trans (add_le_add
      (hd.trans (div_le_div₀ (by have hc := (norm_nonneg _).trans hC; positivity)
        (by linarith only [hn])
        (Nat.cast_pos.mpr hm) hD)) ((abs_sub_comm _ _).le.trans hu))

/-- Uniform comparison for an arbitrary continuous phase within one bin of
the nonroot leaf rank. Both heights have the original physical scale. -/
theorem planar_leaf_uniform (K : Set C(I, ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (t : FiniteTree), M ≤ t.1.numLeaves → finiteNormalizedContourHeight t ∈ K →
      ∀ (i : LeafNodeIndex t.1) (u : I),
        |(u : ℝ) - ((leafNodeOrder t.1 i).val : ℝ) / t.1.numLeaves| ≤
          (t.1.numLeaves : ℝ)⁻¹ →
        dist (finiteNormalizedContourHeight (physicalLeafReroot t ((leafNodeOrder t.1 i).val+1)))
          (physicalReroot u (finiteNormalizedContourHeight t)) < ε := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have ha : 0 < ε / 3 := by positivity
  obtain ⟨δ,hδ,h⟩ := rooted_modulus K hK ha
  obtain ⟨M,hM⟩ := clock_bounds C δ (ε/3) hδ ha
  refine ⟨M,fun t ht hk i u hu => ?_⟩
  obtain ⟨hv,hw,hp⟩ := hM t.1.numLeaves ht
  obtain ⟨r,hr,hd⟩ := leaf_phase t i u hu C (hC _ hk)
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ 2*(ε/3) by positivity)).mpr ?_)
    (by linarith)
  intro s
  obtain ⟨w,hs,he⟩ := angular_height_graph t _ r hr s
  have hm := t.1.numLeaves_pos
  have hl : (t.1.numLeaves : ℝ) ≤ (finiteContourEdgeVisits t).length := by
    rw [finiteContourEdgeVisits_length]
    exact_mod_cast (show t.1.numLeaves ≤ 4 * t.1.numLeaves - 2 by omega)
  have hs' : dist w s < δ := by
    rw [dist_comm]
    have hi := one_div_le_one_div_of_le (Nat.cast_pos.mpr hm) hl
    simp only [one_div] at hi
    exact hs.trans_lt (hi.trans_lt hw)
  have hstep := h t hk _ u w s (hd.trans_lt hp) hs'
  exact (dist_triangle _ _ _).trans ((add_le_add (he.trans hv.le) hstep.le).trans
    (by linarith))

end WP.V5.Brownian.BC.SelectedChildJoint
