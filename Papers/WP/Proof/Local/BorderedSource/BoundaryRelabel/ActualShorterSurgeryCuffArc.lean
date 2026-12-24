import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeodesicWaveSelection

/-! The shorter of the two original cuff arcs is read in its actual
axis parameter, with a finite budget of interior intersection points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint

variable {R : CofiniteSurfaceGroup}

private theorem original_simple_axis_periodic (a : ActualSimpleOriginalCurve R.val) :
    Periodic (projection R.val ∘ a.val.axis) a.val.period := by
  intro u
  change projection R.val (a.val.axis (u+a.val.period)) = projection R.val (a.val.axis u)
  rw [← a.val.translates]
  exact projection_smul R.val a.val.deck _

/-- Two distinct actual intersections choose an oriented subarc of the
first cuff with at most half the remaining projected intersections. -/
theorem exists_actual_shorter_surgery_cuff_arc
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : ActualSimpleOriginalCurve R.val) (hNe : curveTrace a.val ≠ curveTrace b.val)
    (x y : OrbitSurface R.val) (hxy : x ≠ y)
    (hx : x ∈ curveTrace a.val ∩ curveTrace b.val)
    (hy : y ∈ curveTrace a.val ∩ curveTrace b.val) :
    ∃ (u v : ℝ) (K : Finset (OrbitSurface R.val)),
      projection R.val (a.val.axis u) = x ∧ projection R.val (a.val.axis v) = y ∧
      0 < |v-u| ∧ |v-u| < a.val.period ∧
      (∀ z ∈ uIoo u v, projection R.val (a.val.axis z) ∈ curveTrace b.val →
        projection R.val (a.val.axis z) ∈ K) ∧
      2*K.card+2 ≤ actualCurveTraceIntersectionCount a b := by
  classical
  let f := projection R.val ∘ a.val.axis
  let L := a.val.period
  have hf : Periodic f L := original_simple_axis_periodic a
  have hL : 0 < L := a.val.period_pos
  obtain ⟨_,⟨u,rfl⟩,hx'⟩ := hx.1
  obtain ⟨_,⟨v₀,rfl⟩,hy'⟩ := hy.1
  let v := toIcoMod hL u v₀
  have hv : v ∈ Ico u (u+L) := toIcoMod_mem_Ico hL u v₀
  have hy'' : f v = y := (hf.sub_zsmul_eq (toIcoDiv hL u v₀)).trans hy'
  have huv : u < v := lt_of_le_of_ne hv.1 (fun he => hxy (hx'.symm.trans (he ▸ hy'')))
  obtain ⟨F,hF,hCard⟩ := exists_actual_geodesic_intersection_times l a b hNe u
  have huHit : f u ∈ curveTrace b.val := by
    change projection R.val (a.val.axis u) ∈ _
    rw [hx']
    exact hx.2
  have hvHit : f v ∈ curveTrace b.val := by rw [hy'']; exact hy.2
  have huF : u ∈ F := (hF u).mpr ⟨⟨le_rfl,lt_add_of_pos_right u hL⟩,huHit⟩
  have hvF : v ∈ F := (hF v).mpr ⟨hv,hvHit⟩
  let A := F.filter (fun z => u < z ∧ z < v)
  let B := F.filter (fun z => v < z ∧ z < u+L)
  have hMin : 2 * min A.card B.card + 2 ≤ F.card :=
    two_crossing_parameters_shorter_subarc F u v L huF hvF huv
      (fun z hz => ((hF z).mp hz).1)
  by_cases hAB : A.card ≤ B.card
  · refine ⟨u,v,A.image f,hx',hy'',?_,?_,?_,?_⟩
    · rw [abs_of_pos (sub_pos.mpr huv)]
      linarith
    · rw [abs_of_pos (sub_pos.mpr huv)]
      linarith [hv.2]
    · intro z hz hZ
      rw [uIoo_of_le huv.le] at hz
      exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr
        ⟨(hF z).mpr ⟨⟨hz.1.le,hz.2.trans hv.2⟩,hZ⟩,hz⟩,rfl⟩
    · rw [min_eq_left hAB,hCard] at hMin
      have hle := Finset.card_image_le (s := A) (f := f)
      omega
  · let w := v-L
    have hw : w < u := by dsimp [w]; linarith [hv.2]
    have hwAdd : w+L = v := sub_add_cancel _ _
    have hwRead : f w = y := by rw [← hf w,hwAdd]; exact hy''
    refine ⟨u,w,B.image f,hx',hwRead,?_,?_,?_,?_⟩
    · rw [abs_of_neg (sub_neg.mpr hw)]
      linarith
    · rw [abs_of_neg (sub_neg.mpr hw)]
      dsimp [w]
      linarith
    · intro z hz hZ
      rw [uIoo_comm,uIoo_of_le hw.le] at hz
      have hZ' : v < z+L := by dsimp [w] at hz; linarith [hz.1]
      have hPeriod : z+L ∈ Ico u (u+L) := ⟨huv.le.trans hZ'.le,by linarith [hz.2]⟩
      have hHit : projection R.val (a.val.axis (z+L)) ∈ curveTrace b.val := by
        change f (z+L) ∈ _
        rw [hf]
        exact hZ
      exact Finset.mem_image.mpr ⟨z+L,Finset.mem_filter.mpr
        ⟨(hF (z+L)).mpr ⟨hPeriod,hHit⟩,hZ',hPeriod.2⟩,hf z⟩
    · rw [min_eq_right (le_of_not_ge hAB),hCard] at hMin
      have hle := Finset.card_image_le (s := B) (f := f)
      omega

end WP.V5.BoundaryRelabelProposal
