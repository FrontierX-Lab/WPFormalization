import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Piecewise
import Papers.WP.Proof.Topology.PlanarPolygonTimedEar

/-! A timed polygon on its supporting rail and the exact final embedded base chord. -/

section

/-! The chronological vertices of a simple polyline on one side of
its base rail give the literal cyclic polygon needed for timed ears. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem rail_arc_corner_indices_distinct (n : ℕ) (i : ZMod (n + 3)) :
    i - 1 ≠ i ∧ i ≠ i + 1 ∧ i - 1 ≠ i + 1 := by
  have h₁ : (1 : ZMod (n + 3)) ≠ 0 := ClosedPolygon.one_ne_zero' (m := n)
  have h₂ : (2 : ZMod (n + 3)) ≠ 0 := by
    intro h
    have hVal := congrArg ZMod.val h
    rw [show (2 : ZMod (n + 3)) = ((2 : ℕ) : ZMod (n + 3)) from rfl,
      ZMod.val_natCast_of_lt (by omega : 2 < n + 3), ZMod.val_zero] at hVal
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact h₁ (by linear_combination -h)
  · intro h
    exact h₁ (by linear_combination -h)
  · intro h
    exact h₂ (by linear_combination -h)

/-- Build the genuine Jordan polygon on the chronological vertices of
the embedded timed arc. Its designated last edge is precisely the rail. -/
theorem exists_labelled_polygon_of_timed_rail_arc
    (m : ℕ) (τ : ℕ → ℝ) (hτ : StrictMono τ) (p : ℝ → ℂ)
    (hp : InjOn p (Icc (τ 0) (τ (m+2))))
    (hCell : ∀ i < m+2, ∀ x ∈ Icc (τ i) (τ (i+1)),
      complexToPolygonPlane (p x) = AffineMap.lineMap
        (complexToPolygonPlane (p (τ i))) (complexToPolygonPlane (p (τ (i+1)))) ((x-τ i)/(τ (i+1)-τ i)))
    (L : Plane →L[ℝ] ℝ) (r : ℝ)
    (hStart : L (complexToPolygonPlane (p (τ 0))) = r)
    (hFinish : L (complexToPolygonPlane (p (τ (m+2)))) = r)
    (hAbove : ∀ x ∈ Ioo (τ 0) (τ (m+2)), r < L (complexToPolygonPlane (p x)))
    (hGP : ∀ i j k : ℕ, i ≤ m+2 → j ≤ m+2 → k ≤ m+2 → i ≠ j → j ≠ k → i ≠ k →
      Plane.det (complexToPolygonPlane (p (τ i))-complexToPolygonPlane (p (τ j)))
        (complexToPolygonPlane (p (τ k))-complexToPolygonPlane (p (τ j))) ≠ 0) :
    ∃ P : PolygonWithBase, P.size = m ∧
      ClosedPolygon.AllTriplesNoncollinear P.polygon ∧
      (∀ j ≤ m+2, P.orderedVertex j = complexToPolygonPlane (p (τ j))) ∧
      P.polygon.carrier = (complexToPolygonPlane ∘ p) '' Icc (τ 0) (τ (m+2)) ∪
        segment ℝ (complexToPolygonPlane (p (τ (m+2)))) (complexToPolygonPlane (p (τ 0))) := by
  let e := complexToPolygonPlane
  let N := m+3
  let b : ZMod N := (m+2 : ℕ)
  have hbVal : b.val = m+2 := ZMod.val_natCast_of_lt (by omega)
  have hbZero : b+1 = 0 := by
    change ((m+2 : ℕ) : ZMod N)+1 = 0
    rw [←Nat.cast_one,←Nat.cast_add]
    exact ZMod.natCast_self N
  let v (i : ZMod N) : Plane := e (p (τ i.val))
  have hRange (i : ℕ) (hi : i ≤ m+2) : τ i ∈ Icc (τ 0) (τ (m+2)) :=
    ⟨hτ.monotone (Nat.zero_le _),hτ.monotone hi⟩
  have hVal (i : ZMod N) : i.val ≤ m+2 := by
    have H : i.val < m+3 := ZMod.val_lt i
    omega
  have hNatInj (i j : ZMod N) (h : i.val = j.val) : i=j :=
    (ZMod.natCast_zmod_val i).symm.trans ((congrArg (fun n : ℕ => (n : ZMod N)) h).trans (ZMod.natCast_zmod_val j))
  have hInj : Injective v := by
    intro i j h
    apply hNatInj
    exact hτ.injective (hp (hRange _ (hVal i)) (hRange _ (hVal j)) (e.injective h))
  have hCastSucc (i : ZMod N) (hi : i≠b) : (i+1).val = i.val+1 := by
    have hlt : i.val < m+2 := lt_of_le_of_ne (hVal i) (fun he => hi (hNatInj _ _ (he.trans hbVal.symm)))
    have he : i+1 = ((i.val+1 : ℕ) : ZMod N) := by
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    rw [he,ZMod.val_natCast_of_lt (by omega)]
  have hCellImage (i : ZMod N) (hi : i≠b) :
      (e ∘ p) '' Icc (τ i.val) (τ (i.val+1)) = segment ℝ (v i) (v (i+1)) := by
    have hlt : i.val < m+2 := lt_of_le_of_ne (hVal i) (fun he => hi (hNatInj _ _ (he.trans hbVal.symm)))
    simpa only [v,hCastSucc i hi] using
      complex_affine_arc_cell_image p _ _ (hτ (Nat.lt_succ_self i.val)) (hCell i.val hlt)
  have hCellIn (i : ZMod N) (hi : i≠b) :
      Icc (τ i.val) (τ (i.val+1)) ⊆ Icc (τ 0) (τ (m+2)) :=
    Icc_subset_Icc (hRange _ (hVal i)).1 (hRange _ (by rw [←hCastSucc i hi]; exact hVal _)).2
  have hOnRail (z : Plane) (hz : z ∈ segment ℝ (v b) (v (b+1))) : L z = r := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s,_,rfl⟩ := hz
    rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul]
    change (1-s)*L (e (p (τ b.val)))+s*L (e (p (τ (b+1).val))) = r
    rw [hbVal,hbZero,ZMod.val_zero,hStart,hFinish]
    ring
  have hAtEnd (x : ℝ) (hx : x ∈ Icc (τ 0) (τ (m+2))) (h : L (e (p x)) = r) :
      x=τ 0 ∨ x=τ (m+2) := by
    by_contra! H
    exact (hAbove x ⟨lt_of_le_of_ne hx.1 H.1.symm,lt_of_le_of_ne hx.2 H.2⟩).ne' h
  have hMeet (i j : ZMod N) (hij : i≠j) :
      segment ℝ (v i) (v (i+1)) ∩ segment ℝ (v j) (v (j+1)) ⊆ {v i,v (i+1)} := by
    rintro z ⟨hz,hz'⟩
    change z = v i ∨ z = v (i+1)
    by_cases hi : i=b
    · subst i
      rw [←hCellImage j hij.symm] at hz'
      obtain ⟨x,hx,rfl⟩ := hz'
      have h := hAtEnd x (hCellIn j hij.symm hx) (hOnRail _ hz)
      rw [hbZero]
      rcases h with h | h
      · exact Or.inr (by rw [h]; rfl)
      · exact Or.inl (by rw [h]; unfold v; rw [hbVal]; rfl)
    rw [←hCellImage i hi] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    have hBetween : x = τ i.val ∨ x = τ (i.val+1) := by
      by_cases hj : j=b
      · subst j
        rcases hAtEnd x (hCellIn i hi hx) (hOnRail _ hz') with h | h
        · exact Or.inl (hx.1.antisymm (h.trans_le (hτ.monotone (Nat.zero_le _)))).symm
        · exact Or.inr (hx.2.antisymm ((hRange _ (by rw [←hCastSucc i hi]; exact hVal _)).2.trans_eq h.symm))
      rw [←hCellImage j hj] at hz'
      obtain ⟨y,hy,hEq⟩ := hz'
      have hXY : y=x := hp (hCellIn _ hj hy) (hCellIn _ hi hx) (e.injective hEq)
      subst y
      rcases lt_or_gt_of_ne (fun h => hij (hNatInj _ _ h)) with h | h
      · exact Or.inr (hx.2.antisymm ((hτ.monotone (Nat.succ_le_of_lt h)).trans hy.1))
      · exact Or.inl (((hτ.monotone (Nat.succ_le_of_lt h)).trans' hy.2).antisymm hx.1)
    rcases hBetween with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; unfold v; rw [hCastSucc _ hi]; rfl)
  have hDet (i j k : ZMod N) (hi : i≠j) (hj : j≠k) (hk : i≠k) :
      Plane.det (v i-v j) (v k-v j) ≠ 0 :=
    hGP i.val j.val k.val (hVal _) (hVal _) (hVal _)
      (fun h => hi (hNatInj _ _ h)) (fun h => hj (hNatInj _ _ h)) (fun h => hk (hNatInj _ _ h))
  let Q : ClosedPolygon m := ⟨v,hInj,hMeet,fun i => by
    obtain ⟨h₀,h₁,h₂⟩ := rail_arc_corner_indices_distinct m i
    exact hDet _ _ _ h₀ h₁ h₂⟩
  let P : PolygonWithBase := ⟨m,Q,b⟩
  refine ⟨P,rfl,hDet,?_,?_⟩
  · intro j hj
    change v (b+1+(j : ZMod N)) = e (p (τ j))
    rw [hbZero,zero_add]
    unfold v
    rw [ZMod.val_natCast_of_lt (by omega)]
  · change (⋃ i : ZMod N, segment ℝ (v i) (v (i+1))) =
      (e ∘ p) '' Icc (τ 0) (τ (m+2)) ∪ segment ℝ (e (p (τ (m+2)))) (e (p (τ 0)))
    have hBase : segment ℝ (v b) (v (b+1)) = segment ℝ (e (p (τ (m+2)))) (e (p (τ 0))) := by
      unfold v
      rw [hbVal,hbZero,ZMod.val_zero]
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      by_cases hb : i=b
      · exact Or.inr (hBase ▸ hb ▸ hi)
      exact Or.inl (image_mono (hCellIn i hb) (hCellImage i hb ▸ hi))
    · rintro (⟨x,hx,rfl⟩ | hz)
      · obtain ⟨i,hi,hx'⟩ := exists_cell_of_finite_parameter_partition τ (m+2) (by omega) x hx
        have hiVal : (i : ZMod N).val = i := ZMod.val_natCast_of_lt (by omega)
        have hbNe : (i : ZMod N) ≠ b := by
          intro h
          have h' := congrArg ZMod.val h
          rw [hiVal,hbVal] at h'
          omega
        apply mem_iUnion.mpr
        refine ⟨(i : ZMod N),?_⟩
        rw [←hCellImage _ hbNe,hiVal]
        exact mem_image_of_mem _ hx'
      · exact mem_iUnion.mpr ⟨b,hBase.symm ▸ hz⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! The exact bounded polygon region stays above its supporting rail. -/

noncomputable section
set_option autoImplicit false

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- The closed bounded component of a polygon remains in every closed
linear half-plane containing the original polygon carrier. -/
theorem closed_polygon_region_above_supporting_rail
    {m : ℕ} (P : ClosedPolygon m) (L : Plane →L[ℝ] ℝ) (hL : Surjective L) (r : ℝ)
    (hCarrier : ∀ z ∈ P.carrier, r ≤ L z) :
    ∀ z ∈ closure (inside P.carrier), r ≤ L z := by
  let U := {z : Plane | L z < r}
  have hConn : IsPreconnected U :=
    (convex_halfSpace_lt L.toLinearMap.isLinear r).isPreconnected
  have hOpen : IsOpen U := isOpen_lt L.continuous continuous_const
  have hNotBounded : ¬ Bornology.IsBounded U := by
    intro hB
    have hImage : L '' U = Iio r := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact hz
      intro hx
      obtain ⟨z,rfl⟩ := hL x
      exact ⟨z,hx,rfl⟩
    have hBoundReal := L.lipschitzWith.isBounded_image hB
    rw [hImage] at hBoundReal
    obtain ⟨c,hc⟩ := (isBounded_iff_bddBelow_bddAbove.mp hBoundReal).1
    have hBelow : min c r-1 ∈ Iio r := by
      exact (sub_lt_self _ (zero_lt_one : (0 : ℝ) < 1)).trans_le (min_le_right _ _)
    exact ((sub_lt_self _ (zero_lt_one : (0 : ℝ) < 1)).trans_le (min_le_left c r)).not_ge (hc hBelow)
  have hComplement : U ⊆ P.carrierᶜ := by
    intro z hz hz'
    exact (show L z < r from hz).not_ge (hCarrier z hz')
  have hUnion : U ⊆ inside P.carrier ∪ outside P.carrier := by
    rw [inside_union_outside]
    exact hComplement
  have hJ := P.isSeparating_carrier
  have hOutside : U ⊆ outside P.carrier :=
    (hConn.subset_or_subset hJ.isOpen_inside hJ.isOpen_outside disjoint_inside_outside hUnion).resolve_left
      (fun h => hNotBounded (hJ.isBounded_inside.subset h))
  have h' : closure (inside P.carrier) ⊆ Uᶜ := by
    apply closure_minimal _ hOpen.isClosed_compl
    intro z hz hzU
    exact disjoint_left.mp disjoint_inside_outside hz (hOutside hzU)
  intro z hz
  exact not_lt.mp (h' hz)

/-- A timed arc whose exterior tails lie below or on the supporting
rail gives an ear input when those tails avoid the closed base chord. -/
theorem exists_timed_polygon_arc_of_supporting_rail_with_tail_avoidance
    (m n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) (A : ℕ → ℕ) (hA : StrictMono A)
    (hLast : A (m+2) ≤ n+1) (p : ℝ → ℂ) (hp : Continuous p)
    (hInj : InjOn p (Icc (t 0) (t (n+1))))
    (hFine : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i+1)),
      p x = AffineMap.lineMap (p (t i)) (p (t (i+1))) ((x-t i)/(t (i+1)-t i)))
    (hCell : ∀ i < m+2, ∀ x ∈ Icc (t (A i)) (t (A (i+1))),
      complexToPolygonPlane (p x) = AffineMap.lineMap
        (complexToPolygonPlane (p (t (A i)))) (complexToPolygonPlane (p (t (A (i+1)))))
        ((x-t (A i))/(t (A (i+1))-t (A i))))
    (L : Plane →L[ℝ] ℝ) (hL : Surjective L) (r : ℝ)
    (hStart : L (complexToPolygonPlane (p (t (A 0)))) = r)
    (hFinish : L (complexToPolygonPlane (p (t (A (m+2))))) = r)
    (hAbove : ∀ x ∈ Ioo (t (A 0)) (t (A (m+2))), r < L (complexToPolygonPlane (p x)))
    (hOff : ∀ x ∈ Icc (t 0) (t (n+1)), x ∉ Icc (t (A 0)) (t (A (m+2))) →
      L (complexToPolygonPlane (p x)) ≤ r ∧ complexToPolygonPlane (p x) ∉
        segment ℝ (complexToPolygonPlane (p (t (A (m+2))))) (complexToPolygonPlane (p (t (A 0)))))
    (hGP : ∀ i j k : ℕ, i ≤ m+2 → j ≤ m+2 → k ≤ m+2 → i ≠ j → j ≠ k → i ≠ k →
      Plane.det (complexToPolygonPlane (p (t (A i)))-complexToPolygonPlane (p (t (A j))))
        (complexToPolygonPlane (p (t (A k)))-complexToPolygonPlane (p (t (A j)))) ≠ 0) :
    ∃ (P : PolygonWithBase) (PArc : TimedPolygonArc t n P), P.size = m ∧
      ClosedPolygon.AllTriplesNoncollinear P.polygon ∧ PArc.slots = A ∧ PArc.arc = p ∧
      P.polygon.carrier = (complexToPolygonPlane ∘ p) '' Icc (t (A 0)) (t (A (m+2))) ∪
        segment ℝ (complexToPolygonPlane (p (t (A (m+2))))) (complexToPolygonPlane (p (t (A 0)))) := by
  let τ := t ∘ A
  let e := complexToPolygonPlane
  change L (e (p (τ 0))) = r at hStart
  change L (e (p (τ (m+2)))) = r at hFinish
  have hτ := ht.comp hA
  have hSub : Icc (τ 0) (τ (m+2)) ⊆ Icc (t 0) (t (n+1)) :=
    Icc_subset_Icc (ht.monotone (Nat.zero_le _)) (ht.monotone hLast)
  obtain ⟨P,hSize,hPGP,hVertices,hCarrier⟩ :=
    exists_labelled_polygon_of_timed_rail_arc m τ hτ p (hInj.mono hSub)
      hCell L r hStart hFinish hAbove hGP
  have hSide : ∀ z ∈ P.polygon.carrier, r ≤ L z := by
    intro z hz
    rw [hCarrier] at hz
    rcases hz with ⟨x,hx,rfl⟩ | hz
    · by_cases h : x=τ 0
      · exact h ▸ hStart.ge
      by_cases h' : x=τ (m+2)
      · exact h' ▸ hFinish.ge
      exact (hAbove x ⟨lt_of_le_of_ne hx.1 (fun hEq => h hEq.symm),lt_of_le_of_ne hx.2 h'⟩).le
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s,_,rfl⟩ := hz
    rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul]
    change r ≤ (1-s) * L (e (p (τ (m+2))))+s * L (e (p (τ 0)))
    rw [hStart,hFinish]
    linarith
  have hSep := jordan_curve_theorem P.polygon.isJordanCurve_carrier
  have hInterior : ∀ z ∈ inside P.polygon.carrier, r < L z := by
    have hSub : L '' inside P.polygon.carrier ⊆ Ici r := by
      rintro _ ⟨z,hz,rfl⟩
      exact closed_polygon_region_above_supporting_rail P.polygon L hL r hSide z (subset_closure hz)
    have hOpen : IsOpen (L '' inside P.polygon.carrier) := L.isOpenMap hL _ hSep.isOpen_inside
    intro z hz
    have hz' : L z ∈ interior (Ici r) := interior_maximal hSub hOpen (mem_image_of_mem L hz)
    simpa only [interior_Ici,mem_Ioi] using hz'
  let PArc : TimedPolygonArc t n P :=
    ⟨A,hA,hSize ▸ hLast,p,hp,hInj,hFine,by
      intro i hi x hx
      rw [hSize] at hi
      rw [hVertices i (by omega),hVertices (i+1) (by omega)]
      exact hCell i hi x hx,by
      intro x hx hx' hRegion
      rw [hSize] at hx'
      have h := hOff x hx hx'
      rw [(IsRegionOf.inside P.polygon.carrier).closure_eq hSep] at hRegion
      rcases hRegion with hin | hboundary
      · exact (hInterior _ hin).not_ge h.1
      rw [hCarrier] at hboundary
      rcases hboundary with ⟨y,hy,he⟩ | hbase
      · exact hx' ((hInj (hSub hy) hx (e.injective he)) ▸ hy)
      · exact h.2 hbase⟩
  exact ⟨P,PArc,hSize,hPGP,rfl,rfl,hCarrier⟩


/-- A timed arc above its rail gives the full timed-ear input, provided
the unchanged original complementary time intervals stay on the other side. -/
theorem exists_timed_polygon_arc_of_supporting_rail
    (m n : ℕ) (t : ℕ → ℝ) (ht : StrictMono t) (A : ℕ → ℕ) (hA : StrictMono A)
    (hLast : A (m+2) ≤ n+1) (p : ℝ → ℂ) (hp : Continuous p)
    (hInj : InjOn p (Icc (t 0) (t (n+1))))
    (hFine : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i+1)),
      p x = AffineMap.lineMap (p (t i)) (p (t (i+1))) ((x-t i)/(t (i+1)-t i)))
    (hCell : ∀ i < m+2, ∀ x ∈ Icc (t (A i)) (t (A (i+1))),
      complexToPolygonPlane (p x) = AffineMap.lineMap
        (complexToPolygonPlane (p (t (A i)))) (complexToPolygonPlane (p (t (A (i+1)))))
        ((x-t (A i))/(t (A (i+1))-t (A i))))
    (L : Plane →L[ℝ] ℝ) (hL : Surjective L) (r : ℝ)
    (hStart : L (complexToPolygonPlane (p (t (A 0)))) = r)
    (hFinish : L (complexToPolygonPlane (p (t (A (m+2))))) = r)
    (hAbove : ∀ x ∈ Ioo (t (A 0)) (t (A (m+2))), r < L (complexToPolygonPlane (p x)))
    (hBelow : ∀ x ∈ Icc (t 0) (t (n+1)), x ∉ Icc (t (A 0)) (t (A (m+2))) →
      L (complexToPolygonPlane (p x)) < r)
    (hGP : ∀ i j k : ℕ, i ≤ m+2 → j ≤ m+2 → k ≤ m+2 → i ≠ j → j ≠ k → i ≠ k →
      Plane.det (complexToPolygonPlane (p (t (A i)))-complexToPolygonPlane (p (t (A j))))
        (complexToPolygonPlane (p (t (A k)))-complexToPolygonPlane (p (t (A j)))) ≠ 0) :
    ∃ (P : PolygonWithBase) (PArc : TimedPolygonArc t n P), P.size = m ∧
      ClosedPolygon.AllTriplesNoncollinear P.polygon ∧ PArc.slots = A ∧ PArc.arc = p ∧
      P.polygon.carrier = (complexToPolygonPlane ∘ p) '' Icc (t (A 0)) (t (A (m+2))) ∪
        segment ℝ (complexToPolygonPlane (p (t (A (m+2))))) (complexToPolygonPlane (p (t (A 0)))) := by
  apply exists_timed_polygon_arc_of_supporting_rail_with_tail_avoidance m n t ht A hA hLast p hp hInj hFine hCell L hL r hStart hFinish hAbove _ hGP
  intro x hx hx'
  refine ⟨(hBelow x hx hx').le,?_⟩
  rw [segment_eq_image_lineMap]
  rintro ⟨s,_,hs⟩
  have he := congrArg L hs
  rw [AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,hStart,hFinish] at he
  change (1-s)*r+s*r = L (complexToPolygonPlane (p x)) at he
  linarith [hBelow x hx hx']


end WP.Spectral.RelativeGeodesic

end

section

/-! The terminal piecewise-affine base chord is continuous and is
exactly the final embedded arc of the finite relative schedule. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- The timed base chord retains every old fine time formula and
the direct final embedding and sheet membership of the last phase. -/
theorem timed_polygon_base_chord_properties
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (U : Set ℂ) (P : PolygonWithBase)
    (PArc : TimedPolygonArc t n P) (q : ℝ → ℂ)
    (W : FiniteSafeVertexTrack t n U (t (PArc.slots 0)) (t (PArc.slots (P.size+2))) PArc.arc q)
    (hSteps : 0 < W.steps)
    (hChord : ∀ x ∈ Icc (t (PArc.slots 0)) (t (PArc.slots (P.size+2))),
      q x = AffineMap.lineMap (PArc.arc (t (PArc.slots 0))) (PArc.arc (t (PArc.slots (P.size+2))))
        ((x-t (PArc.slots 0))/(t (PArc.slots (P.size+2))-t (PArc.slots 0))))
    (hOff : ∀ x, x ∉ Ioo (t (PArc.slots 0)) (t (PArc.slots (P.size+2))) → q x = PArc.arc x) :
    Continuous q ∧ InjOn q (Icc (t 0) (t (n+1))) ∧ MapsTo q (Icc (t 0) (t (n+1))) U ∧
      ∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j+1)),
        q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
  classical
  let a := t (PArc.slots 0)
  let b := t (PArc.slots (P.size+2))
  have hab : a < b := ht (PArc.strictSlots (by omega))
  let pch (x : ℝ) := AffineMap.lineMap (PArc.arc a) (PArc.arc b) ((x-a)/(b-a))
  have hC : Continuous pch := by
    unfold pch
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have he : q = (Icc a b).piecewise pch PArc.arc := by
    funext x
    by_cases hx : x ∈ Icc a b
    · rw [piecewise_eq_of_mem _ _ _ hx]
      exact hChord x hx
    rw [piecewise_eq_of_notMem _ _ _ hx]
    exact hOff x (fun hh => hx (Ioo_subset_Icc_self hh))
  have hCont : Continuous q := by
    rw [he]
    apply Continuous.piecewise _ hC PArc.continuousArc
    intro x hx
    rw [frontier_Icc hab.le] at hx
    rcases hx with h | h
    · change x=a at h
      rw [h]
      change AffineMap.lineMap (PArc.arc a) (PArc.arc b) ((a-a)/(b-a)) = PArc.arc a
      rw [sub_self,zero_div,AffineMap.lineMap_apply_zero]
    · change x=b at h
      rw [h]
      change AffineMap.lineMap (PArc.arc a) (PArc.arc b) ((b-a)/(b-a)) = PArc.arc b
      rw [div_self (sub_ne_zero.mpr hab.ne'),AffineMap.lineMap_apply_one]
  have hFine (j : ℕ) (hj : j ≤ n) (x : ℝ) (hx : x ∈ Icc (t j) (t (j+1))) :
      q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
    have hOutside (hDisj : Disjoint (Icc (t j) (t (j+1))) (Ioo a b)) :
        q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
      have hTime : t j ≤ t (j+1) := (ht (Nat.lt_succ_self _)).le
      have ho : ∀ y ∈ Icc (t j) (t (j+1)), y ∉ Ioo a b :=
        fun y hy hz => disjoint_left.mp hDisj hy hz
      rw [hOff x (ho x hx),hOff (t j) (ho _ ⟨le_rfl,hTime⟩),hOff (t (j+1)) (ho _ ⟨hTime,le_rfl⟩)]
      exact PArc.fineCell j hj x hx
    by_cases hl : j < PArc.slots 0
    · apply hOutside
      exact disjoint_left.mpr (fun y hy hz => hz.1.not_ge (hy.2.trans (ht.monotone (by omega))))
    by_cases hr : PArc.slots (P.size+2) ≤ j
    · apply hOutside
      exact disjoint_left.mpr (fun y hy hz => hz.2.not_ge ((ht.monotone hr).trans hy.1))
    exact affine_time_formula_on_subinterval q (PArc.arc a) (PArc.arc b) hab
      (ht (Nat.lt_succ_self j)) (ht.monotone (by omega)) (ht.monotone (by omega)) hChord x hx
  obtain ⟨g,hIn,hMap,hgFine⟩ := W.safe (W.steps-1) (by omega) 1 ⟨zero_le_one,le_rfl⟩
  have hLast : W.steps-1+1 = W.steps := Nat.sub_add_cancel hSteps
  have hEq : EqOn q g (Icc (t 0) (t (n+1))) := by
    intro x hx
    obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    rw [hFine j (by omega) x hx',hgFine j (by omega) x hx',AffineMap.lineMap_apply_one,
      AffineMap.lineMap_apply_one,hLast,W.finish]
  exact ⟨hCont,hIn.congr hEq.symm,hMap.congr hEq.symm,hFine⟩


end WP.Spectral.RelativeGeodesic

end
