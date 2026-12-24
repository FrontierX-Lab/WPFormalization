import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCubicFanAtlas
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedLeafLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalCubic

/-! At an actual generic labelled original shape, the positive quotient fan
and the literal original cubic indices are in cyclic-corner-preserving bijection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot

private theorem finite_shape_leaf_count (s : Shape) : s.numLeaves = s.numNodes + 1 := by
  induction s with
  | nil => rfl
  | node a l r hl hr => simp only [BinaryTree.numLeaves,BinaryTree.numNodes,hl,hr]; omega

private theorem fixed_generic_positive_center_fan_unique {Γ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Γ n) (i : Fin n)
    (h : ∀ e : ActualOriginPositiveCenter S i, actualOriginPositiveFaceValence S i e = 3)
    (p q : ActualOriginPositiveFanCell S i) (he : p.1 = q.1) : p = q := by
  classical
  obtain ⟨e,p⟩ := p
  obtain ⟨e',q⟩ := q
  change e = e' at he
  subst e'
  let C := actualOriginNearestPoles S.lift.group (S.atlas.scaling (S.labels i))
    (actualOriginPositiveCenterLift S i e)
  let A := actualOriginPositiveAnchor S i e
  let L (ab : actualOriginPositiveFanPairs A C) :=
    actualOriginQuotientFanVertex S i (.inl ⟨e,ab⟩)
  have hCard : C.ncard = 3 := h e
  have hFinite : C.Finite := Set.finite_of_ncard_ne_zero (by rw [hCard]; decide)
  have hOri (ab : actualOriginPositiveFanPairs A C) : 0 < orient (L ab 0) (L ab 1) (L ab 2) := by
    simpa only [L,actual_origin_lifted_base_vertex_eq] using
      (actual_origin_lifted_fan_vertex_geometry S i (.inl ⟨e,ab⟩,1)).2
  have hInject (ab : actualOriginPositiveFanPairs A C) : Function.Injective (L ab) :=
    actual_finite_wp_injective_positive_corners (L ab) (hOri ab)
  have hRange (ab : actualOriginPositiveFanPairs A C) : range (L ab) = C := by
    apply Set.eq_of_subset_of_ncard_le _ _ hFinite
    · rintro z ⟨j,rfl⟩
      have he := ab.property.2
      fin_cases j
      · exact he.1
      · exact he.2.1
      · exact he.2.2
    · rw [hCard,Set.ncard_range_of_injective (hInject ab),Nat.card_fin]
  have hAnchor : L p 2 = L q 2 := rfl
  have hFinitePairs (a b : ℝ) (hEq : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
      (finiteKleinIdeal a) = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
        (finiteKleinIdeal b)) : a = b := by
    have hDisk (r : ℝ) : finiteKleinIdeal r ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff,finiteKleinIdeal_norm]
    have h := kleinAction_injOn_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ A)
      (hDisk a) (hDisk b) hEq
    have hCoord (r : ℝ) : (finiteKleinIdeal r).re / (1 - (finiteKleinIdeal r).im) = r := by
      simp only [finiteKleinIdeal]
      field_simp [show 1 + r^2 ≠ 0 by positivity]
      ring
    rw [←hCoord a,←hCoord b,h]
  have hRange₃ (ab : actualOriginPositiveFanPairs A C) : range (L ab) = {L ab 0,L ab 1,L ab 2} := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp
    · rintro (rfl | rfl | rfl)
      · exact mem_range_self 0
      · exact mem_range_self 1
      · exact mem_range_self 2
  have hHull : convexHull ℝ ({L p 0,L p 1,L p 2} : Set ℂ) =
      convexHull ℝ {L q 0,L q 1,L q 2} := by
    rw [←hRange₃ p,←hRange₃ q,hRange p,hRange q]
  rcases actual_origin_equal_oriented_triangle_hulls_cyclic _ _ _ _ _ _ (hOri p) (hOri q) hHull with
    hEq | hEq | hEq
  · have hPair : p.val = q.val := Prod.ext (hFinitePairs _ _ hEq.1.symm)
      (hFinitePairs _ _ hEq.2.1.symm)
    exact congrArg (Sigma.mk e) (Subtype.ext hPair)
  · have h := (hInject p) (hEq.2.2.symm.trans hAnchor.symm)
    norm_num at h
  · have h := (hInject p) (hEq.2.2.symm.trans hAnchor.symm)
    norm_num at h

private theorem original_cubic_vertex_of_angles (t : FiniteTree) (v : Vertex (.inl t)) (ab : ℝ × ℝ)
    (h : vertexAngles (.inl t) v = some ab) :
    ∃ j : CubicIndex t.1, actualCubicVertex t j = v := by
  let E := (vertexPartitionEquiv t.1).trans (vertexIndexEquiv t)
  obtain ⟨k,rfl⟩ := E.surjective v
  rcases k with k | k
  · exact ⟨k,rfl⟩
  · change vertexAngles (.inl t) (vertexIndexEquiv t (vertexPartitionEquiv t.1 (.inr k))) = _ at h
    rw [actual_vertexAngles_leaf] at h
    cases h

set_option maxHeartbeats 1300000 in
-- The two finite carriers have exactly the same original positive cubic cardinality.
/-- The same actual positive quotient cells can be summed over the original
cubic indices, with their exact lifts and cyclic sides. -/
theorem exists_actual_finite_wp_cubic_fan_equiv_of_valences (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (h : ActualOriginExactFanValences R.cusps (Fin.last (t.val.1.numLeaves + 1)))
    (hf : let _ := R.cusps.discrete; let _ := R.cusps.free;
      OrbitSurface.area R.cusps.lift.group univ ≠ ⊤)
    (hArea : let _ := R.cusps.discrete; let _ := R.cusps.free;
      (OrbitSurface.area R.cusps.lift.group univ).toReal =
        2 * Real.pi * (((t.val.1.numLeaves + 2 : ℕ) : ℝ) - 2)) :
    let i := Fin.last (t.val.1.numLeaves + 1)
    ∃ e : ActualOriginPositiveFanCell R.cusps i ≃ CubicIndex t.val.1,
      ∀ p, ∃ (d : R.cusps.lift.group) (r : Fin 3), ∀ k,
        finiteOriginKleinTileCorner t R (actualCubicVertex t.val (e p),d) (k + r) =
          actualOriginQuotientFanVertex R.cusps i (.inl p) k := by
  intro i
  classical
  let S := R.cusps
  let _ : Finite (ActualOriginQuotientFanCell S i) := actual_origin_quotient_fan_cells_finite S i
  let _ : Finite (ActualOriginPositiveFanCell S i) :=
    Finite.of_injective
      (Sum.inl : ActualOriginPositiveFanCell S i → ActualOriginQuotientFanCell S i)
      Sum.inl_injective
  let _ : Finite (ActualOriginNullFanCell S i) :=
    Finite.of_injective (Sum.inr : ActualOriginNullFanCell S i → ActualOriginQuotientFanCell S i)
      Sum.inr_injective
  have hCub (p : ActualOriginPositiveFanCell S i) :=
    exists_actual_finite_wp_positive_fan_cubic_atlas t R hN p
  choose v d r ab y hAng hy₁ hy₂ hCenter hCorners using hCub
  have hModel (p : ActualOriginPositiveFanCell S i) :=
    original_cubic_vertex_of_angles t.val (v p) (ab p) (hAng p)
  choose j hj using hModel
  have hi : Function.Injective j := by
    intro p q hp
    have hV : v p = v q := (hj p).symm.trans ((congrArg (actualCubicVertex t.val) hp).trans (hj q))
    have he := hAng p
    rw [hV,hAng q] at he
    have ha : ab p = ab q := (Option.some.inj he).symm
    have hY : y p = y q := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · exact (hy₁ p).trans (ha ▸ (hy₁ q).symm)
      · exact (hy₂ p).trans (ha ▸ (hy₂ q).symm)
    have hProj : (p.1 : OrbitSurface S.lift.group) = q.1 := by
      rw [←(actual_origin_positive_center_lift_spec S i p.1).2,
        ←(actual_origin_positive_center_lift_spec S i q.1).2]
      apply (OrbitSurface.projection_eq_iff S.lift.group _ _).2
      refine ⟨d q * (d p)⁻¹,?_⟩
      rw [hCenter p,hCenter q,hV,hY]
      change ((d q * (d p)⁻¹ : S.lift.group) : SL(2, ℝ)) •
          (((d p : SL(2, ℝ)) * finiteOriginKleinChart t R (v q)) • y q) = _
      rw [←mul_smul,Subgroup.coe_mul,Subgroup.coe_inv]
      congr 1
      group
    exact fixed_generic_positive_center_fan_unique S i h.1 p q (Subtype.ext hProj)
  let eNull := Equiv.ofBijective (fun u : ActualOriginNullFanCell S i => u.1)
    (actual_origin_null_fan_label_bijective_of_period_valences S i h.2)
  have hNull : Nat.card (ActualOriginNullFanCell S i) + 1 = t.val.1.numLeaves + 2 := by
    rw [Nat.card_congr eNull]
    simpa only [Finite.card_option,Nat.card_fin] using Nat.card_congr (Equiv.optionSubtypeNe i)
  have hTotal := actual_origin_quotient_fan_genus_zero_card S i (by omega) hf hArea
  have hSplit : Nat.card (ActualOriginQuotientFanCell S i) =
      Nat.card (ActualOriginPositiveFanCell S i) + Nat.card (ActualOriginNullFanCell S i) :=
    Nat.card_sum
  have hCardC : Nat.card (CubicIndex t.val.1) = t.val.1.numNodes := cubicIndex_card t.val.1
  have hLeaf := finite_shape_leaf_count t.val.1
  have hCard : Nat.card (ActualOriginPositiveFanCell S i) = Nat.card (CubicIndex t.val.1) := by
    omega
  let _ : Fintype (ActualOriginPositiveFanCell S i) := Fintype.ofFinite _
  let _ : Fintype (CubicIndex t.val.1) := Fintype.ofFinite _
  have hCard' : Fintype.card (ActualOriginPositiveFanCell S i) =
      Fintype.card (CubicIndex t.val.1) := by
    simpa only [Nat.card_eq_fintype_card] using hCard
  have hb : Function.Bijective j := (Fintype.bijective_iff_injective_and_card j).2 ⟨hi,hCard'⟩
  let e := Equiv.ofBijective j hb
  refine ⟨e,fun p => ⟨d p,r p,?_⟩⟩
  intro k
  change finiteOriginKleinTileCorner t R (actualCubicVertex t.val (j p),d p) (k + r p) = _
  rw [hj p]
  exact hCorners p k

/-- Generic labelled geometry identifies the actual positive fan with the original cubics. -/
theorem exists_actual_finite_wp_cubic_fan_equiv (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (h : ActualOriginGenericLabelledGeometry R.cusps)
    (hf : let _ := R.cusps.discrete; let _ := R.cusps.free;
      OrbitSurface.area R.cusps.lift.group univ ≠ ⊤)
    (hArea : let _ := R.cusps.discrete; let _ := R.cusps.free;
      (OrbitSurface.area R.cusps.lift.group univ).toReal =
        2 * Real.pi * (((t.val.1.numLeaves + 2 : ℕ) : ℝ) - 2)) :
    let i := Fin.last (t.val.1.numLeaves + 1)
    ∃ e : ActualOriginPositiveFanCell R.cusps i ≃ CubicIndex t.val.1,
      ∀ p, ∃ (d : R.cusps.lift.group) (r : Fin 3), ∀ k,
        finiteOriginKleinTileCorner t R (actualCubicVertex t.val (e p),d) (k + r) =
          actualOriginQuotientFanVertex R.cusps i (.inl p) k :=
  exists_actual_finite_wp_cubic_fan_equiv_of_valences t R hN
    (actual_origin_generic_labelled_fan_exact_valences R.cusps _ h) hf hArea

end WP.V5.Brownian.BC.FiniteForestGeometry
