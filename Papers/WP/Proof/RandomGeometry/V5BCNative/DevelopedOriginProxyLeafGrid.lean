import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyLabelPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource

/-! The exact finite leaf grid of the original proxy uses the same top
points as the actual developed red contour, including the incoming root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped MatrixGroups UpperHalfPlane unitInterval
open Set

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw CodeCoordinates
open WP.V5.Brownian WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint

private theorem actual_horocycle_point_mem_proxy_at_leaf_visit
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (i j : Fin (t.val.1.numLeaves+1)) (z : ℍ) :
    let R := F.realize t
    let N := t.val.1.numLeaves
    let Γ := (finiteCofiniteGroup F t).val
    let l := finiteStrictLift F t
    (R.leafLabels j).val.val = finitePhysicalLeafAddressAt t i →
    projection Γ z ∈ cuspUnitHorocycle R.cusps ⟨j.val,by omega⟩ →
    WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z ∈
      actualFiniteContourHorocycle F N t (actualFiniteContourLeafTimes N t i) := by
  intro R N Γ l hAddr hz
  let T := actualFiniteContourLeafTimes N t
  let k := nearestLeafIndex T (T i)
  have he : |(T i:ℝ)-(T k:ℝ)| ≤ 0 := by
    simpa only [sub_self,abs_zero] using nearestLeafIndex_min T (T i) i
  have hTime : T k = T i := by
    apply Subtype.ext
    exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))).symm
  obtain ⟨v,_,hv⟩ := finitePhysicalLeafAddressAt_leaf t k
  obtain ⟨w,_,hw⟩ := finitePhysicalLeafAddressAt_leaf t i
  have hAddressTime : finiteContourLeafVisitTime t.val v.val = finiteContourLeafVisitTime t.val w.val := by
    change finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t k) =
      finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i) at hTime
    rwa [←hv,←hw] at hTime
  have hK : finitePhysicalLeafAddressAt t k = finitePhysicalLeafAddressAt t i := by
    rw [←hv,←hw,finiteContourLeafVisitTime_injective t.val hAddressTime]
  rw [←finite_leaf_actual_unit_horocycle t R j] at hz
  obtain ⟨r,hr⟩ := hz
  let u : ℍ := ⟨⟨r,1⟩,one_pos⟩
  unfold actualFiniteContourHorocycle
  change WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z ∈
    range (fun r : ℝ => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
      (chartAt (.inl t.val) (finitePhysicalLeafAddressAt t k) • (⟨⟨r,1⟩,one_pos⟩ : ℍ)))
  refine ⟨r,(liftForward_bijective Γ l).injective ?_⟩
  change projection Γ (chartAt (.inl t.val) (finitePhysicalLeafAddressAt t k) • u) = projection Γ z
  rw [hK,←hAddr,←actual_chart_eq_chartAt]
  exact hr

/-- Every actual original leaf-grid time has its height-maximizing point
at the corresponding indexed red-contour stop, on that exact proxy
horocycle. The size and the leaf address are the original ones. -/
theorem finiteOrigin_actual_proxy_grid_leaf_top (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (x : ℕ → ℝ) (i : Fin (t.val.1.numLeaves+1)) :
    let R := F.realize t
    let D := (finiteContourOppositeVisits t.val).length
    let N := t.val.1.numLeaves
    let P := finiteOriginUnitFrame t R
    let l := finiteStrictLift F t
    ∀ (_rows : (j : Fin D) → FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val j.val)
      (x j.val) (x (j.val+1))),
      ∃ (a : ℕ) (z : ℍ) (v : Vertex (.inl t.val)), a ≤ D ∧
        (actualOppositeContourLeafTimes N t i:ℝ) = (a:ℝ)/(D:ℝ) ∧
        v.val = finitePhysicalLeafAddressAt t i ∧ z.re = x a ∧
        z.im = Real.exp (-incomingLabel (.inl t.val) v/2)/finiteOriginPeriod t R ∧
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (P • z) ∈
          actualFiniteContourHorocycle F N t (actualFiniteContourLeafTimes N t i) := by
  intro R D N P l rows
  have hD : 0 < D := finiteContourOppositeVisits_length_pos t.val
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  cases hA : finitePhysicalLeafAddressAt t i with
  | none =>
      let j : Fin D := ⟨D-1,by omega⟩
      let q := finiteOppositeVisitAt t.val j.val
      let row := rows j
      have hLast : (finiteContourOppositeVisits t.val)[j.val]? = some ([],false) := by
        have he : j.val = (finiteContourOppositeVisits t.val).length-1 := rfl
        rw [he,←List.getLast?_eq_getElem?]
        exact (contourOppositeVisits_head_last _).2
      have hQ : q = ([],false) := by simp [q,finiteOppositeVisitAt,hLast]
      change finiteOppositeVisitAt t.val j.val = ([],false) at hQ
      obtain ⟨z,hx,hy,k,hK,hMem⟩ := row.incoming_root_canonical_top (congrArg Prod.fst hQ)
      have hV : row.parent.val = none := by simpa only [hQ,Prod.fst,tagParent] using row.parent_eq
      have hName : (R.leafLabels k).val.val = finitePhysicalLeafAddressAt t i := by rw [hK,hV,hA]
      have hL : incomingLabel (.inl t.val) row.child = incomingLabel (.inl t.val) row.parent := by
        have he : row.child.val = some [] := by simpa only [hQ,Prod.fst] using row.child_eq
        simp [incomingLabel,he,hV,trace]
      refine ⟨D,z,row.parent,le_rfl,?_,hV,?_,hy.trans (by rw [hL]),?_⟩
      · simp [actualOppositeContourLeafTimes,hA,finiteContourLeafVisitTime,hD'.ne']
      · have hJ : j.val+1 = D := by dsimp [j]; omega
        simpa only [hQ,Prod.snd,Bool.false_eq_true,ite_false,hJ] using hx
      · exact actual_horocycle_point_mem_proxy_at_leaf_visit F t i k (P • z) hName hMem
  | some p =>
      obtain ⟨j,hVisit,hTime⟩ := actualOppositeContourLeafTimes_at_entry_end N t i p hA
      let q := finiteOppositeVisitAt t.val j.val
      let row := rows j
      have hQ : q = (p,true) := by
        simpa only [q,finiteOppositeVisitAt,List.getElem?_eq_getElem j.isLt,Option.getD_some,
          List.get_eq_getElem] using hVisit
      change finiteOppositeVisitAt t.val j.val = (p,true) at hQ
      have hV : row.child.val = some p := by simpa only [hQ,Prod.fst] using row.child_eq
      obtain ⟨v,hLeaf,hAddr⟩ := finitePhysicalLeafAddressAt_leaf t i
      have he : row.child = v := Subtype.ext (hV.trans (hAddr.trans hA).symm)
      obtain ⟨z,hx,hy,k,hK,hMem⟩ := row.folded_canonical_top (he.symm ▸ hLeaf)
      have hName : (R.leafLabels k).val.val = finitePhysicalLeafAddressAt t i := by rw [hK,hV,hA]
      refine ⟨j.val+1,z,row.child,j.isLt,?_,hV,?_,hy,?_⟩
      · simpa only [Nat.cast_add,Nat.cast_one] using hTime
      · simpa only [hQ,Prod.snd,ite_true] using hx
      · exact actual_horocycle_point_mem_proxy_at_leaf_visit F t i k (P • z) hName hMem

/-- The signed label at the original leaf-grid entry, read from its literal address. -/
def actualFiniteContourLeafLabel (t : StrictFiniteTree 0) (i : Fin (t.val.1.numLeaves+1)) : ℝ :=
  (((finitePhysicalLeafAddressAt t i).bind (trace (.inl t.val))).map Prod.snd).getD 0

/-- On the actual finite leaf grid, the two circle-direction paths bound
BC's literal cross-horocycle infimum. Each interval uses exactly the
visits in the matching indexed original contour. This is the finite
geometric inequality of BC Proposition 41. -/
theorem finiteOrigin_actual_proxy_grid_label_upper
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (x : ℕ → ℝ) (hx : StrictMono x) (h₀ : x 0 = 0)
    (i j : Fin (t.val.1.numLeaves+1))
    (hij : actualOppositeContourLeafTimes t.val.1.numLeaves t i < actualOppositeContourLeafTimes t.val.1.numLeaves t j) :
    let R := F.realize t
    let D := (finiteContourOppositeVisits t.val).length
    let N := t.val.1.numLeaves
    let T := actualFiniteContourLeafTimes N t
    let u := actualFiniteContourLeafLabel t i
    let v := actualFiniteContourLeafLabel t j
    x D = 1 →
    ∀ (rows : (k : Fin D) → FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val k.val)
      (x k.val) (x (k.val+1))),
      ∃ a b : ℕ, a < b ∧ b ≤ D ∧
        (actualOppositeContourLeafTimes N t i:ℝ) = (a:ℝ)/(D:ℝ) ∧
        (actualOppositeContourLeafTimes N t j:ℝ) = (b:ℝ)/(D:ℝ) ∧
        ∀ m m' : ℝ, m ≤ u → m ≤ v → m' ≤ u → m' ≤ v →
          (∀ k : Fin D, a ≤ k.val → k.val < b → m ≤ incomingLabel (.inl t.val) (rows k).child) →
          (∀ k : Fin D, (b ≤ k.val ∨ k.val < a) → m' ≤ incomingLabel (.inl t.val) (rows k).child) →
          actualFiniteContourProxyDistance F N t (T i) (T j) ≤
            min ((u+v-2*m)/2) ((u+v-2*m')/2)+2*Real.log (N:ℝ)+10 := by
  intro R D N T u v hD rows
  obtain ⟨a,p,w,ha,hTimeA,hw,hp,haI,hMemA⟩ := finiteOrigin_actual_proxy_grid_leaf_top F t x i rows
  obtain ⟨b,q,z,hb,hTimeB,hz,hq,hbI,hMemB⟩ := finiteOrigin_actual_proxy_grid_leaf_top F t x j rows
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr (finiteContourOppositeVisits_length_pos t.val)
  have habR : (a:ℝ) < (b:ℝ) := by
    change (actualOppositeContourLeafTimes N t i:ℝ) < (actualOppositeContourLeafTimes N t j:ℝ) at hij
    rw [hTimeA,hTimeB,div_lt_div_iff_of_pos_right hD'] at hij
    exact hij
  have hab : a < b := Nat.cast_lt.mp habR
  refine ⟨a,b,hab,hb,hTimeA,hTimeB,?_⟩
  intro m m' hm₀ hm₁ hm₀' hm₁' hMin hMin'
  have hU : incomingLabel (.inl t.val) w = u := by unfold incomingLabel u actualFiniteContourLeafLabel; rw [hw]
  have hV : incomingLabel (.inl t.val) z = v := by unfold incomingLabel v actualFiniteContourLeafLabel; rw [hz]
  rw [hU] at haI
  rw [hV] at hbI
  have hBound := finiteOrigin_actual_contour_leaf_label_bounds F t hN x hx h₀ D hD p q hab hb hp hq u v m m'
    hm₀ hm₁ hm₀' hm₁' rows haI hbI hMin hMin'
  let P := finiteOriginUnitFrame t R
  let l := finiteStrictLift F t
  let Γ := (finiteCofiniteGroup F t).val
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let : DiscreteTopology l.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete _ Γ.property.2
  let : IsCancelSMul l.group ℍ := WP.V5.Stage1.CoherentLift.classicalLift_free _ Γ.property.2
  let sl := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let native := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
  let X := actualFiniteContourHorocycle F N t (T i)
  let Y := actualFiniteContourHorocycle F N t (T j)
  let W : Set ℝ := {d | ∃ p ∈ X, ∃ q ∈ Y, d = dist p q}
  have hd : dist (sl (P • p)) (sl (P • q)) = dist (native (P • p)) (native (P • q)) :=
    (lift_distance Γ l (sl (P • p)) (sl (P • q))).trans
      (lift_distance Γ R.cusps.lift (native (P • p)) (native (P • q))).symm
  have hBdd : BddBelow W := ⟨0,by rintro _ ⟨_,_,_,_,rfl⟩; exact dist_nonneg⟩
  change sInf W ≤ _
  refine (csInf_le hBdd ⟨_,hMemA,_,hMemB,rfl⟩).trans ?_
  rw [hd]
  exact hBound

end WP.V5.Brownian.BC
