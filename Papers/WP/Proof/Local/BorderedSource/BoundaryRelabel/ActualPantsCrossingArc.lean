import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCurveCrossings
import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PeriodicFibers

/-! A simple geodesic outside the reference pants system has an actual
arc between consecutive crossings of the original cuffs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.ConformalWitness.RootedGeodesics

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}

/-- An original transverse competitor outside the reference cuffs admits
an actual nonempty arc between consecutive crossings through a pants
interior, within at most one full physical period. -/
theorem exists_actual_pants_consecutive_crossing_arc
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (a : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hne : ∀ i, curveTrace a ≠ curveTrace (D.axis i)) :
    ∃ (s t : ℝ) (i j : Fin (pantsDimension g n)),
      s < t ∧ t ≤ s+a.period ∧
      projection R.val (a.axis s) ∈ curveTrace (D.axis i) ∧
      projection R.val (a.axis t) ∈ curveTrace (D.axis j) ∧
      MapsTo (projection R.val ∘ a.axis) (Ioo s t) (surfaceCutComplement D.axis) := by
  classical
  let I := Fin (pantsDimension g n)
  let f := projection R.val ∘ a.axis
  let S : Set ℝ := {t | t ∈ Ico 0 a.period ∧ ∃ i : I, f t ∈ curveTrace (D.axis i)}
  have hF : Function.Periodic f a.period := by
    intro t
    change projection R.val (a.axis (t+a.period)) = projection R.val (a.axis t)
    rw [←a.translates]
    exact projection_smul R.val a.deck (a.axis t)
  have hFin : S.Finite := by
    apply Set.Finite.of_injOn (f := f) (t := ⋃ i : I, curveTrace a ∩ curveTrace (D.axis i))
    · intro t ht
      obtain ⟨_,i,hi⟩ := ht
      exact mem_iUnion.mpr ⟨i,mem_image_of_mem _ (mem_range_self t),hi⟩
    · exact ha.mono fun t ht => ht.1
    · exact Set.finite_iUnion fun i =>
        actual_distinct_cuff_trace_intersection_finite l a (D.axis i) (hne i)
  have hNonempty : S.Nonempty := by
    rcases actual_pants_cuff_intersection_or_member l D a ha with h | ⟨i,x,hax,hx⟩
    · obtain ⟨i,h⟩ := h
      exact (hne i h).elim
    · obtain ⟨y,⟨t,rfl⟩,hy⟩ := hax
      let u := toIcoMod a.period_pos 0 t
      have hu : u ∈ Ico 0 a.period := toIcoMod_mem_Ico' a.period_pos t
      have hU : f u = f t := hF.sub_zsmul_eq (toIcoDiv a.period_pos 0 t)
      exact ⟨u,hu,i,(hU.trans hy).symm ▸ hx⟩
  obtain ⟨s,hs,hMin⟩ := S.exists_min_image id hFin hNonempty
  let Q : Set ℝ := insert (s+a.period) (S ∩ Ioi s)
  have hQ : Q.Finite := (hFin.inter_of_left (Ioi s)).insert _
  obtain ⟨t,ht,hFirst⟩ := Q.exists_min_image id hQ ⟨s+a.period,mem_insert _ _⟩
  have hst : s < t := by
    rcases mem_insert_iff.mp ht with h | h
    · subst t
      exact lt_add_of_pos_right s a.period_pos
    · exact h.2
  have htEnd : t ≤ s+a.period := hFirst _ (mem_insert _ _)
  obtain ⟨i,hi⟩ := hs.2
  have hlast : ∃ j : I, f t ∈ curveTrace (D.axis j) := by
    rcases mem_insert_iff.mp ht with h | h
    · exact ⟨i,by rw [h,hF]; exact hi⟩
    · exact h.1.2
  obtain ⟨j,hj⟩ := hlast
  refine ⟨s,t,i,j,hst,htEnd,hi,hj,fun u hu k hku => ?_⟩
  by_cases hPeriod : u < a.period
  · have hMem : u ∈ Q := mem_insert_of_mem _ ⟨⟨⟨hs.1.1.trans hu.1.le,hPeriod⟩,k,hku⟩,hu.1⟩
    exact hu.2.not_ge (hFirst u hMem)
  · let u₀ := u-a.period
    have hu₀ : u₀ ∈ Ico 0 a.period := by
      constructor
      · exact sub_nonneg.mpr (le_of_not_gt hPeriod)
      · dsimp only [u₀]
        linarith only [hu.2,htEnd,hs.1.2]
    have hPeriod' : f u₀ = f u := by
      rw [←hF u₀]
      congr 1
      exact sub_add_cancel u a.period
    have hMem : u₀ ∈ S := ⟨hu₀,k,hPeriod'.symm ▸ hku⟩
    have hle : s ≤ u₀ := hMin u₀ hMem
    dsimp only [u₀] at hle
    linarith only [hle,hu.2,htEnd]


/-- The consecutive crossing arc is embedded on its open interval and
lies in a single actual component of the original cut surface. -/
theorem exists_actual_embedded_pants_crossing_arc
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (a : PSLAxis R.val)
    (ha : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (hne : ∀ i, curveTrace a ≠ curveTrace (D.axis i)) :
    ∃ (s t : ℝ) (i j : Fin (pantsDimension g n)) (v : SurfaceCutComponent D.axis),
      s < t ∧ t ≤ s+a.period ∧
      projection R.val (a.axis s) ∈ curveTrace (D.axis i) ∧
      projection R.val (a.axis t) ∈ curveTrace (D.axis j) ∧
      InjOn (projection R.val ∘ a.axis) (Ioo s t) ∧
      ∀ u ∈ Ioo s t, ∃ hu : projection R.val (a.axis u) ∈ surfaceCutComplement D.axis,
        ConnectedComponents.mk ⟨_,hu⟩ = v := by
  obtain ⟨s,t,i,j,hst,ht,hi,hj,hMap⟩ := exists_actual_pants_consecutive_crossing_arc l D a ha hne
  let f := projection R.val ∘ a.axis
  let F (u : Ioo s t) : SurfaceCutPoint D.axis := ⟨f u.val,hMap u.property⟩
  let u₀ : Ioo s t := ⟨(s+t)/2,by constructor <;> linarith⟩
  let v := ConnectedComponents.mk (F u₀)
  refine ⟨s,t,i,j,v,hst,ht,hi,hj,?_,?_⟩
  · have hF : Function.Periodic f a.period := by
      intro r
      change projection R.val (a.axis (r+a.period)) = projection R.val (a.axis r)
      rw [←a.translates]
      exact projection_smul R.val a.deck (a.axis r)
    intro x hx y hy hEq
    have hx' : x-s ∈ Icc 0 a.period := by constructor <;> linarith [hx.1,hx.2]
    have hy' : y-s ∈ Icc 0 a.period := by constructor <;> linarith [hy.1,hy.2]
    have h : f (s+(x-s)) = f (s+(y-s)) := by
      rw [show s+(x-s) = x by ring,show s+(y-s) = y by ring]
      exact hEq
    rcases periodic_shift_closed_fibers a.period_pos hF ha s (x-s) (y-s) hx' hy' h with h | h | h
    · linarith
    · linarith [h.1,hx.1]
    · linarith [h.2,hy.1]
  · intro u hu
    refine ⟨hMap hu,?_⟩
    have hF : Continuous f := (continuous_projection R.val).comp a.isometry.continuous
    have hC : Continuous F := (hF.comp continuous_subtype_val).subtype_mk _
    let _ : PreconnectedSpace (Ioo s t) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    have hMem : (⟨u,hu⟩ : Ioo s t) ∈ connectedComponent u₀ := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _
    exact ConnectedComponents.coe_eq_coe'.mpr (hC.mapsTo_connectedComponent u₀ hMem)

end WP.V5.BoundaryRelabelProposal
