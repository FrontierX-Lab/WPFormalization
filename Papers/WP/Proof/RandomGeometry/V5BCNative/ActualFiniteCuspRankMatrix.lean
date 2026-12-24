import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteContourProxyBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginWidthBorel

/-! A finite matrix of original unit-horocycle distances indexed by the
ordered contour leaves and the distinguished cusp. Its entries are Borel
without a measurable choice of the realization's peripheral enumeration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint

private def finitePhysicalGridLabel (t : StrictFiniteTree 0) (i : ℕ) : ℝ :=
  (((finitePhysicalLeafAddressAt t i).bind (trace (.inl t.val))).map Prod.snd).getD 0

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem measurable_finitePhysicalGridLabel (i : ℕ) :
    Measurable (fun t : StrictFiniteTree 0 => finitePhysicalGridLabel t i) := by
  let g (q : StrictFiniteTree 0×Option (List Bool)) : ℝ :=
    ((q.2.bind (trace (.inl q.1.val))).map Prod.snd).getD 0
  have hg : Measurable g := by
    apply measurable_prod_option
    · exact measurable_const
    · apply measurable_from_prod_countable_left
      intro p
      exact (measurable_trace_label p).comp (measurable_inl.comp measurable_subtype_coe)
  exact hg.comp (measurable_id.prodMk (measurable_finitePhysicalLeafAddressAt i))

/-- The full original cusp matrix. The final rank is the distinguished
origin. Both mixed entries use the exact BC (66) expression. -/
def actualFiniteCuspRankMatrix (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (t : StrictFiniteTree 0) (i j : Fin (n+2)) : ℝ :=
  let T := actualFiniteContourLeafTimes n t
  let d (k : Fin (n+1)) := Real.log (finiteOriginPeriod t (F.realize t))+finitePhysicalGridLabel t k/2
  Fin.lastCases (Fin.lastCases 0 d j)
    (fun k => Fin.lastCases (d k) (fun l => actualFiniteContourProxyDistance F n t (T k) (T l)) j) i

@[simp] theorem actualFiniteCuspRankMatrix_castSucc_castSucc
    (F : ClassicalFiniteGeometrySource) (n : ℕ) (t : StrictFiniteTree 0) (i j : Fin (n+1)) :
    actualFiniteCuspRankMatrix F n t i.castSucc j.castSucc =
      actualFiniteContourProxyDistance F n t (actualFiniteContourLeafTimes n t i)
        (actualFiniteContourLeafTimes n t j) := by
  simp only [actualFiniteCuspRankMatrix,Fin.lastCases_castSucc]

@[simp] theorem actualFiniteCuspRankMatrix_last_castSucc
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (i : Fin (t.val.1.numLeaves+1)) :
    actualFiniteCuspRankMatrix F t.val.1.numLeaves t (Fin.last (t.val.1.numLeaves+1)) i.castSucc =
      Real.log (finiteOriginPeriod t (F.realize t))+actualFiniteContourLeafLabel t i/2 := by
  simp only [actualFiniteCuspRankMatrix, Fin.lastCases_last,Fin.lastCases_castSucc,
    finitePhysicalGridLabel,actualFiniteContourLeafLabel]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem measurable_actualFiniteCuspRankMatrix (F : ClassicalFiniteGeometrySource) (n : ℕ) :
    Measurable (fun p : StrictFiniteTree 0×(Fin (n+2)×Fin (n+2)) =>
      actualFiniteCuspRankMatrix F n p.1 p.2.1 p.2.2) := by
  apply measurable_from_prod_countable_left
  rintro ⟨i,j⟩
  have hD (k : Fin (n+1)) : Measurable (fun t : StrictFiniteTree 0 =>
      Real.log (finiteOriginPeriod t (F.realize t))+finitePhysicalGridLabel t k/2) :=
    (measurable_finiteOriginPeriod F).log.add ((measurable_finitePhysicalGridLabel k).div_const 2)
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [actualFiniteCuspRankMatrix]
    · simpa [actualFiniteCuspRankMatrix] using hD l
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa [actualFiniteCuspRankMatrix] using hD k
    · let readouts (t : StrictFiniteTree 0) : StrictFiniteTree 0×(I×I) :=
        (t,(actualFiniteContourLeafTimes n t k,actualFiniteContourLeafTimes n t l))
      have hRead : Measurable readouts :=
        measurable_id.prodMk ((measurable_actualFiniteContourLeafTimes n k).prodMk
          (measurable_actualFiniteContourLeafTimes n l))
      simp only [actualFiniteCuspRankMatrix_castSucc_castSucc]
      let proxy (p : StrictFiniteTree 0×(I×I)) :=
        actualFiniteContourProxyDistance F n p.1 p.2.1 p.2.2
      have hm : Measurable proxy := measurable_actualFiniteContourProxyDistance F n
      have hObs : Measurable (proxy ∘ readouts) := hm.comp hRead
      change Measurable (proxy ∘ readouts)
      exact hObs

private theorem lifted_unit_proxy_comm {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (i j : Fin n) :
    liftedLabelledUnitProxyDistance C i j = liftedLabelledUnitProxyDistance C j i := by
  let _ := C.discrete
  unfold liftedLabelledUnitProxyDistance
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    exact ⟨y,hy,x,hx,he.trans (dist_comm _ _)⟩
  · rintro ⟨x,hx,y,hy,he⟩
    exact ⟨y,hy,x,hx,he.trans (dist_comm _ _)⟩

private theorem lifted_unit_proxy_self {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (i : Fin n) :
    liftedLabelledUnitProxyDistance C i i = 0 := by
  rw [liftedLabelledUnitProxyDistance_eq_psl]
  let x := projection Γ ((QuotientGroup.mk (C.atlas.scaling (C.labels i)) : PSL2) •
    (⟨⟨0,1⟩,one_pos⟩ : ℍ))
  have hx : x ∈ cuspUnitHorocycle C i := ⟨0,rfl⟩
  have hNon (a b : OrbitSurface Γ) : 0 ≤ quotientDistance Γ a b := by
    obtain ⟨u,rfl⟩ := projection_surjective Γ a
    obtain ⟨v,rfl⟩ := projection_surjective Γ b
    exact Metric.infDist_nonneg
  apply le_antisymm
  · exact csInf_le ⟨0,by rintro _ ⟨_,_,_,_,rfl⟩; exact hNon _ _⟩
      ⟨x,hx,x,hx,(quotientDistance_self _ _).symm⟩
  · exact Real.sInf_nonneg (by rintro _ ⟨_,_,_,_,rfl⟩; exact hNon _ _)

private theorem nearest_at_exact_leaf_time (t : StrictFiniteTree 0)
    (i : Fin (t.val.1.numLeaves+1)) :
    nearestLeafIndex (actualFiniteContourLeafTimes t.val.1.numLeaves t)
      (actualFiniteContourLeafTimes t.val.1.numLeaves t i) = i := by
  let T := actualFiniteContourLeafTimes t.val.1.numLeaves t
  let k := nearestLeafIndex T (T i)
  have hK : T k = T i := by
    have h : |(T i:ℝ)-(T k:ℝ)| ≤ 0 := by simpa only [sub_self,abs_zero] using nearestLeafIndex_min T (T i) i
    exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))).symm
  obtain ⟨v,_,hv⟩ := finitePhysicalLeafAddressAt_leaf t k
  obtain ⟨w,_,hw⟩ := finitePhysicalLeafAddressAt_leaf t i
  change finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t k) =
    finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i) at hK
  rw [←hv,←hw] at hK
  apply finitePhysicalLeafAddressAt_injective t
  change finitePhysicalLeafAddressAt t k = finitePhysicalLeafAddressAt t i
  rw [←hv,←hw,finiteContourLeafVisitTime_injective t.val hK]

private theorem exists_physical_rank_perm (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    let N := t.val.1.numLeaves
    let R := F.realize t
    ∃ e : Equiv.Perm (Fin (N+1)), ∀ i, (R.leafLabels (e i)).val.val = finitePhysicalLeafAddressAt t i := by
  intro N R
  have h (i : Fin (N+1)) : ∃ j : Fin (N+1), (R.leafLabels j).val.val = finitePhysicalLeafAddressAt t i := by
    obtain ⟨v,hv,hA⟩ := finitePhysicalLeafAddressAt_leaf t i
    obtain ⟨j,hj⟩ := R.leafLabels.surjective ⟨v,hv⟩
    exact ⟨j,(congrArg (fun v : {v : Vertex (.inl t.val) // IsLeaf (.inl t.val) v} => v.val.val) hj).trans hA⟩
  choose f hf using h
  have hInj : Function.Injective f := by
    intro i j he
    apply finitePhysicalLeafAddressAt_injective t
    change finitePhysicalLeafAddressAt t i = finitePhysicalLeafAddressAt t j
    rw [←hf i,←hf j,he]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hInj),hf⟩

/-- Pointwise, all entries of the Borel matrix are the original physical
peripheral pairs under one permutation fixing the distinguished rank. -/
theorem actualFiniteCuspRankMatrix_eq_physical (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) :
    let N := t.val.1.numLeaves
    ∃ e : Equiv.Perm (Fin (N+2)), e (Fin.last (N+1)) = Fin.last (N+1) ∧
      ∀ i j, actualFiniteCuspRankMatrix F N t i j =
        liftedLabelledUnitProxyDistance (F.realize t).cusps (e i) (e j) := by
  intro N
  let R := F.realize t
  let T := actualFiniteContourLeafTimes N t
  obtain ⟨e,he⟩ := exists_physical_rank_perm F t
  let E : Equiv.Perm (Fin (N+2)) :=
    { toFun := Fin.lastCases (Fin.last _) (fun i => (e i).castSucc)
      invFun := Fin.lastCases (Fin.last _) (fun i => (e.symm i).castSucc)
      left_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i
      right_inv := fun i => Fin.lastCases (by simp) (fun j => by simp) i }
  have hLast : E (Fin.last (N+1)) = Fin.last _ := by simp [E]
  have hCast (i : Fin (N+1)) : E i.castSucc = (e i).castSucc := by simp [E]
  have hLabel (i j : Fin (N+1)) (hj : (R.leafLabels j).val.val =
      finitePhysicalLeafAddressAt t (nearestLeafIndex T (T i))) : j = e i := by
    rw [nearest_at_exact_leaf_time] at hj
    apply R.leafLabels.injective
    exact Subtype.ext (Subtype.ext (hj.trans (he i).symm))
  have hMixed (i : Fin (N+1)) : liftedLabelledUnitProxyDistance R.cusps (Fin.last (N+1)) (e i).castSucc =
      Real.log (finiteOriginPeriod t R)+finitePhysicalGridLabel t i/2 := by
    obtain ⟨j,hj,hEq⟩ := actual_finite_origin_unit_proxy_eq_nearest_label F t hN (T i)
    have hJ := hLabel i j hj
    rw [hJ,nearest_at_exact_leaf_time] at hEq
    exact hEq
  have hOrd (i j : Fin (N+1)) : actualFiniteContourProxyDistance F N t (T i) (T j) =
      liftedLabelledUnitProxyDistance R.cusps (e i).castSucc (e j).castSucc := by
    obtain ⟨k,l,hk,hl,hEq⟩ := actual_finite_contour_proxy_eq_physical_unit_pair F t (T i) (T j)
    rw [hLabel i k hk,hLabel j l hl] at hEq
    exact hEq
  refine ⟨E,hLast,fun i j => ?_⟩
  refine Fin.lastCases ?_ (fun k => ?_) i
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa only [actualFiniteCuspRankMatrix,Fin.lastCases_last,hLast] using
        (lifted_unit_proxy_self R.cusps (Fin.last (N+1))).symm
    · simpa only [actualFiniteCuspRankMatrix,Fin.lastCases_last,Fin.lastCases_castSucc,hLast,hCast] using
        (hMixed l).symm
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa only [actualFiniteCuspRankMatrix,Fin.lastCases_last,Fin.lastCases_castSucc,hLast,hCast] using
        ((lifted_unit_proxy_comm R.cusps (e k).castSucc (Fin.last (N+1))).trans (hMixed k)).symm
    · simpa only [actualFiniteCuspRankMatrix,Fin.lastCases_castSucc,hCast] using hOrd k l

end WP.V5.Brownian.BC
