import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCornerPairing

/-! The original direction of a plane contour edge is determined by
the order of its two actual visits. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

private theorem addressMap_injective {f : PlaneAddress → PlaneAddress}
    (hf : Function.Injective f) : Function.Injective (PlaneContourVisit.mapAddress f) := by
  rintro ⟨a,b,s⟩ ⟨a',b',s'⟩ h
  obtain ⟨ha,hb,hs⟩ := PlaneContourVisit.mk.inj h
  obtain rfl : a = a' := hf ha
  obtain rfl : b = b' := hf hb
  obtain rfl : s = s' := hs
  rfl

theorem nextSiblingAddress_injective : Function.Injective nextSiblingAddress := by
  intro a b h
  cases a with
  | nil => cases b <;> simp_all [nextSiblingAddress]
  | cons i a => cases b <;> simp_all [nextSiblingAddress]

private theorem idxOf_map_injective {g : PlaneContourVisit → PlaneContourVisit}
    (hg : Function.Injective g) (l : List PlaneContourVisit) (d : PlaneContourVisit) :
    (l.map g).idxOf (g d) = l.idxOf d := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e = d
    · subst e
      simp
    · have h' : g e ≠ g d := fun he => h (hg he)
      rw [List.map_cons,List.idxOf_cons_ne _ h',List.idxOf_cons_ne _ h,ih]

theorem planeContour_idxOf_mapAddress {g : PlaneAddress → PlaneAddress}
    (hg : Function.Injective g) (l : List PlaneContourVisit) (d : PlaneContourVisit) :
    (l.map (PlaneContourVisit.mapAddress g)).idxOf (d.mapAddress g) = l.idxOf d :=
  idxOf_map_injective (addressMap_injective hg) l d

private theorem step_opposite (e : PlaneContourVisit) :
    e.opposite.step = U ↔ e.step = D := by
  cases e with
  | mk a b d => cases d <;> simp [PlaneContourVisit.opposite]

/-- Every up visit occurs before the unique reverse visit of that
same original edge in its rooted contour. -/
theorem planeContour_up_idxOf_lt_opposite (f : PlaneForest) (e : PlaneContourVisit)
    (he : e ∈ planeContour f) (hUp : e.step = U) :
    (planeContour f).idxOf e < (planeContour f).idxOf e.opposite := by
  induction f generalizing e with
  | nil => simp [planeContour] at he
  | node u child siblings ihChild ihSiblings =>
    let up : PlaneContourVisit := ⟨[],[0],U⟩
    let down : PlaneContourVisit := ⟨[0],[],D⟩
    let g := PlaneContourVisit.mapAddress (0 :: ·)
    let b := PlaneContourVisit.mapAddress nextSiblingAddress
    let L := (planeContour child).map g
    let R := (planeContour siblings).map b
    have hEq : planeContour (.node u child siblings) = up :: (L ++ down :: R) := by
      unfold L R up down g b
      rw [planeContour,List.append_assoc,List.append_assoc]
      rfl
    have hN := planeContour_nodup (.node u child siblings)
    rw [hEq] at he hN ⊢
    have noUp := (List.nodup_cons.mp hN).1
    have noBoth := (List.nodup_cons.mp hN).2.disjoint
    have hUpNe (a : PlaneContourVisit) (ha : a ∈ L ++ down :: R) : up ≠ a := by
      rintro rfl
      exact noUp ha
    rcases List.mem_cons.mp he with rfl | he
    · rw [List.idxOf_cons_eq _ rfl,List.idxOf_cons_ne _ up.opposite_ne_self.symm]
      exact Nat.succ_pos _
    · rcases List.mem_append.mp he with heL | heRest
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp heL
        have hRev : g a.opposite ∈ L :=
          List.mem_map.mpr ⟨a.opposite,planeContour_opposite_mem child a ha,rfl⟩
        have hNe := hUpNe (g a) (List.mem_append_left _ heL)
        have hNe' := hUpNe (g a.opposite) (List.mem_append_left _ hRev)
        rw [PlaneContourVisit.opposite_mapAddress,List.idxOf_cons_ne _ hNe,
          List.idxOf_cons_ne _ hNe',List.idxOf_append_of_mem heL,List.idxOf_append_of_mem hRev,
          idxOf_map_injective (addressMap_injective (fun _ _ h => (List.cons.inj h).2)),
          idxOf_map_injective (addressMap_injective (fun _ _ h => (List.cons.inj h).2))]
        exact Nat.succ_lt_succ (ihChild a ha hUp)
      · rcases List.mem_cons.mp heRest with rfl | heR
        · cases hUp
        · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp heR
          have hRev : b a.opposite ∈ R :=
            List.mem_map.mpr ⟨a.opposite,planeContour_opposite_mem siblings a ha,rfl⟩
          have hRest (d : PlaneContourVisit) (hd : d ∈ R) : d ∈ down :: R :=
            List.mem_cons_of_mem _ hd
          have hNot (d : PlaneContourVisit) (hd : d ∈ R) : d ∉ L :=
            fun h => noBoth h (hRest d hd)
          have hNoDown (d : PlaneContourVisit) (hd : d ∈ R) : down ≠ d := by
            rintro rfl
            exact (List.nodup_cons.mp (List.Nodup.of_append_right (List.nodup_cons.mp hN).2)).1 hd
          rw [PlaneContourVisit.opposite_mapAddress,
            List.idxOf_cons_ne _ (hUpNe _ (List.mem_append_right _ (hRest _ heR))),
            List.idxOf_cons_ne _ (hUpNe _ (List.mem_append_right _ (hRest _ hRev))),
            List.idxOf_append_of_notMem (hNot _ heR),List.idxOf_append_of_notMem (hNot _ hRev),
            List.idxOf_cons_ne _ (hNoDown _ heR),List.idxOf_cons_ne _ (hNoDown _ hRev),
            idxOf_map_injective (addressMap_injective nextSiblingAddress_injective),
            idxOf_map_injective (addressMap_injective nextSiblingAddress_injective)]
          have h := ihSiblings a ha hUp
          omega

/-- The first of the two genuine visits is exactly the upwards one. -/
theorem planeContour_step_up_iff_earlier (f : PlaneForest) (e : PlaneContourVisit)
    (he : e ∈ planeContour f) :
    e.step = U ↔ (planeContour f).idxOf e < (planeContour f).idxOf e.opposite := by
  refine ⟨planeContour_up_idxOf_lt_opposite f e he,?_⟩
  intro h
  rcases DyckStep.dichotomy e.step with hu | hd
  · exact hu
  · have h' := planeContour_up_idxOf_lt_opposite f e.opposite
      (planeContour_opposite_mem f e he) ((step_opposite e).mpr hd)
    rw [PlaneContourVisit.opposite_opposite] at h'
    omega

/-- At an actual labelled rank, comparison with its exact opposite
rank recovers the original Dyck direction. -/
theorem planeSpatialVisit_up_iff_earlier (t : BinaryTree (Fin 3)) (z : ℤ)
    (i : PlaneSpatialRank t z) :
    (planeSpatialUnlabelledVisit t z i).step = U ↔
      i.val < (planeSpatialOpposite t z i).val := by
  let W := originalPlaneSpatialContour t z
  let L := W.map SpatialPlaneContourVisit.visit
  let f := BinaryTree.map (fun _ => ()) t
  have hEq : L = planeContour f := originalPlaneSpatialContour_forget t z
  have hLen : L.length = W.length := List.length_map SpatialPlaneContourVisit.visit
  have hN : L.Nodup := hEq.symm ▸ planeContour_nodup f
  have hr (j : PlaneSpatialRank t z) : L.idxOf (planeSpatialUnlabelledVisit t z j) = j.val := by
    have hj : j.val < L.length := hLen.symm ▸ j.isLt
    have h := hN.idxOf_getElem j.val hj
    change L.idxOf (L.get ⟨j.val,hj⟩) = j.val at h
    simpa only [L,W,planeSpatialUnlabelledVisit,List.get_eq_getElem,List.getElem_map] using h
  have he : planeSpatialUnlabelledVisit t z i ∈ L :=
    List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩
  have h := planeContour_step_up_iff_earlier f _ (hEq ▸ he)
  rw [←hEq,←planeSpatialOpposite_visit t z i,hr,hr] at h
  exact h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
