import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierCount
import Papers.WP.Proof.Local.SourceRootCuspClasses.Pattern
import Papers.WP.Proof.Local.TwoRootPhysicalEdges.Volume

/-! The constant counting observable through original cut classes and
original complete individually labelled genus/cusp assignments. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.CarrierCount

open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.ActualSlots
open WP.V5.RootType WP.V5.GlobalEdges WP.V5.GlobalAllocation WP.V5.SourceSlotRealization
open WP.V5.SourceLabels WP.V5.RootCuspClass WP.V5.CutEdgeReindex WP.V5.SlotMatching
open scoped Classical ENNReal BigOperators

universe u v w z

private theorem fixed_type_root_pattern_value {n r : ℕ} (D : MulticurveCutData n r)
    (g h a k : ℕ) (hEuler : (∑ v, D.genus v) + r + 1 = g + D.components)
    (st : ∀ v, WP.Stable (D.genus v) (D.boundaryCount v))
    (hConnected : D.ConnectedWithin Finset.univ) (hLarge : h + k < g)
    (c : Fin D.components) (value : ℝ) :
    (if c ∈ fixedTypeRoots D h a k then value else 0) =
      (k.factorial : ℝ)⁻¹ *
        (if D.genus c = h ∧ cuspCount D c = a then
          patternRootValue D c g hEuler st k value else 0) := by
  have hcusp : CutGraphData.cuspCount D c = cuspCount D c := (cuspCount_eq D c).symm
  by_cases ht : D.genus c = h ∧ cuspCount D c = a
  · simp only [mem_fixedTypeRoots, hcusp, ht.1, ht.2, true_and, ite_true]
    by_cases hk : slotCount D c = k
    · have hdeg : CutGraphData.degree D c = k := hk
      simp only [hdeg, true_and]
      by_cases hs : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b) = c
      · have he := exterior_of_large_genus D c (canonicalLab D c) hs hConnected g hEuler
          (by rw [ht.1, hk]; exact hLarge)
        obtain ⟨i, hi⟩ := he
        have he' : SlotQuotient.HasExterior D c := ⟨canonicalLab D c i, hi⟩
        rw [ite_eq_left hs, ← hk]
        exact (complete_slot_value D c g hEuler st hConnected hs he' value).symm
      · rw [ite_eq_right hs]
        have hv : patternRootValue D c g hEuler st k value = 0 := by
          unfold patternRootValue
          apply Finset.sum_eq_zero
          intro p _
          apply Finset.sum_eq_zero
          intro M _
          exact (hs (matching_actual_star D c p M)).elim
        rw [hv, mul_zero]
    · have hdeg : ¬ CutGraphData.degree D c = k := hk
      simp only [hdeg, false_and, ite_false,
        patternRootValue_wrong_slot D c g hEuler st k (Ne.symm hk) value, mul_zero]
  · have hc : c ∉ fixedTypeRoots D h a k := by
      intro hc
      exact ht ⟨(mem_fixedTypeRoots D h a k c).mp hc |>.1,
        hcusp.symm.trans ((mem_fixedTypeRoots D h a k c).mp hc |>.2.1)⟩
    rw [ite_eq_right hc, ite_eq_right ht, mul_zero]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Actual fixed-type cut-class zero-length sum with its exact orientation
index, root-slot factorial and original ambient cusp-map multiplicity.
Physical edge relabellings still occur explicitly. -/
theorem fixed_type_zero_volume_class_sum {g n r : ℕ} (h a k : ℕ) (hLarge : h + k < g) :
    (∑ o : T.Orbit g n r, (T.coefficient o).toReal *
      ((fixedTypeRoots (T.cut o) h a k).card : ℝ) * (T.cut o).volumeProduct G (fun _ => 0)) =
      (k.factorial : ℝ)⁻¹ *
        ∑ p : SlotPattern k, ∑ q : RootCuspAssignments p g h a (n := n),
          (Fintype.card (Fin r ≃ Fin (Fintype.card p.Edge)) : ℝ) *
            ((skeleton p).cutData q.val.val.1 q.val.val.2).volumeProduct G (fun _ => 0) := by
  let inst (o : T.Orbit g n r) (p : SlotPattern k) : Fintype (TypedMatching (T.cut o) p h a) :=
    typedMatchingFintype (T.cut o) p g h a (T.cut_euler o) (T.cut_stable o)
  let nom (o : T.Orbit g n r) (c : Fin (T.cut o).components) (p : SlotPattern k) :
      Fintype (NominalMatching (T.cut o) c p) :=
    allocationNominalMatchingFintype (T.cut o) c p g (T.cut_euler o) (T.cut_stable o)
  let volumeAtZero (o : T.Orbit g n r) := (T.cut o).volumeProduct G (fun _ => 0)
  let F (o : T.Orbit g n r) (c : Fin (T.cut o).components) :=
    if (T.cut o).genus c = h ∧ cuspCount (T.cut o) c = a then
      patternRootValue (T.cut o) c g (T.cut_euler o) (T.cut_stable o) k (volumeAtZero o) else 0
  have each (o : T.Orbit g n r) : ((fixedTypeRoots (T.cut o) h a k).card : ℝ) * volumeAtZero o =
      (k.factorial : ℝ)⁻¹ * ∑ c, F o c := by
    rw [Finset.mul_sum]
    dsimp only [F]
    simp_rw [← fixed_type_root_pattern_value (T.cut o) g h a k (T.cut_euler o)
      (T.cut_stable o) (T.cut_connected o) hLarge]
    rw [← Finset.sum_filter]
    have he : (Finset.univ.filter fun c => c ∈ fixedTypeRoots (T.cut o) h a k) =
        fixedTypeRoots (T.cut o) h a k := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [he, Finset.sum_const, nsmul_eq_mul]
  have htyped (p : SlotPattern k) :
      let _ : ∀ o : T.Orbit g n r, Fintype (TypedMatching (T.cut o) p h a) :=
        fun o => typedMatchingFintype (T.cut o) p g h a (T.cut_euler o) (T.cut_stable o)
      (∑ o : T.Orbit g n r, (T.coefficient o).toReal *
        ∑ _M : TypedMatching (T.cut o) p h a, volumeAtZero o) =
      ∑ q : RootCuspAssignments p g h a (n := n),
        (Fintype.card (Fin r ≃ Fin (Fintype.card p.Edge)) : ℝ) *
          ((skeleton p).cutData q.val.val.1 q.val.val.2).volumeProduct G (fun _ => 0) := by
    let weight (q : RootCuspAssignments p g h a (n := n))
        (_e : Fin r ≃ Fin (Fintype.card p.Edge)) :=
      ((skeleton p).cutData q.val.val.1 q.val.val.2).volumeProduct G (fun _ => 0)
    have hAssignment := filtered_class_assignment_sum p g h a T weight
    dsimp only at hAssignment ⊢
    simp only [weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hAssignment
    rw [← hAssignment]
    apply Finset.sum_congr rfl
    intro o _
    congr 1
    rw [typed_root_weight_sum (T.cut o) p g h a (T.cut_euler o) (T.cut_stable o)
      (fun _ => volumeAtZero o)]
    apply Finset.sum_congr rfl
    intro M _
    let Q := (skeleton p).cutData M.val.1.val.1 M.val.1.val.2
    have hI := M.val.2.2.volumeProduct_eq G (fun _ => 0) (fun _ => le_rfl) (T.cut_stable o)
    have hQ : ∀ c, WP.Stable (Q.genus c) (Q.boundaryCount c) :=
      (Finset.mem_filter.mp M.val.1.property).2
    exact hI.trans (WP.V5.Stage1.PairEdges.edgePullback_volume_product G Q M.val.2.1 hQ
      (fun _ => 0) (fun _ => le_rfl))
  calc
    _ = (k.factorial : ℝ)⁻¹ * ∑ o : T.Orbit g n r, (T.coefficient o).toReal * ∑ c, F o c := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [mul_assoc, each o]
      ring
    _ = _ := by
      congr 1
      have hF (o : T.Orbit g n r) :
          (∑ c, F o c) =
          ∑ p : SlotPattern k, ∑ _M : TypedMatching (T.cut o) p h a, volumeAtZero o := by
        unfold F patternRootValue
        calc
          _ = ∑ c : Fin (T.cut o).components, ∑ p : SlotPattern k,
              if (T.cut o).genus c = h ∧ cuspCount (T.cut o) c = a then
                ∑ _M : NominalMatching (T.cut o) c p, volumeAtZero o else 0 := by
            apply Finset.sum_congr rfl
            intro c _
            split_ifs <;> simp only [Finset.sum_const_zero]
          _ = ∑ p : SlotPattern k, ∑ c : Fin (T.cut o).components,
              if (T.cut o).genus c = h ∧ cuspCount (T.cut o) c = a then
                ∑ _M : NominalMatching (T.cut o) c p, volumeAtZero o else 0 := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun p _ =>
            flat_root_type_matching_sum (T.cut o) p g h a (T.cut_euler o) (T.cut_stable o)
              (fun _ => volumeAtZero o)
      simp_rw [hF, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => by simpa only [Finset.mul_sum] using htyped p

end WP.V5.Stage1.CarrierCount
