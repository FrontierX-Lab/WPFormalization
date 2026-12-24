import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCuspUnitPairTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyOriginLimit

/-! The finite proxy on the original contour is the literal same
physical pair of cusp labels on the finite WP dictionary's lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint

local instance unitProxyReadoutDiscrete (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  WP.V5.Stage1.CoherentLift.classicalLift_discrete _ (finiteCofiniteGroup F t).val.property.2

private theorem actual_finite_contour_unit_label_eq_preimage (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (s : I) (j : Fin (t.val.1.numLeaves+1))
    (hj : (((F.realize t).leafLabels j).val.val) =
      finitePhysicalLeafAddressAt t (nearestLeafIndex (actualFiniteContourLeafTimes t.val.1.numLeaves t) s)) :
    actualFiniteContourHorocycle F t.val.1.numLeaves t s =
      liftForward (finiteCofiniteGroup F t).val (finiteStrictLift F t) ⁻¹'
        cuspUnitHorocycle (F.realize t).cusps ⟨j.val,by omega⟩ := by
  let R := F.realize t
  let Γ := (finiteCofiniteGroup F t).val
  let l := finiteStrictLift F t
  let B := R.geometry.atlas.chart (R.leafLabels j).val
  let P (x : ℝ) : ℍ := B • (⟨⟨x,1⟩,one_pos⟩ : ℍ)
  have hQ : cuspUnitHorocycle R.cusps ⟨j.val,by omega⟩ =
      range (fun x : ℝ => projection Γ (P x)) := (finite_leaf_actual_unit_horocycle t R j).symm
  have hChart : chartAt (.inl t.val)
      (finitePhysicalLeafAddressAt t (nearestLeafIndex (actualFiniteContourLeafTimes t.val.1.numLeaves t) s)) = B := by
    rw [←hj]
    exact (actual_chart_eq_chartAt R.geometry.atlas (R.leafLabels j).val).symm
  change range (fun x : ℝ => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
    (chartAt (.inl t.val)
      (finitePhysicalLeafAddressAt t (nearestLeafIndex (actualFiniteContourLeafTimes t.val.1.numLeaves t) s)) •
      (⟨⟨x,1⟩,one_pos⟩ : ℍ))) = liftForward Γ l ⁻¹' cuspUnitHorocycle R.cusps ⟨j.val,by omega⟩
  rw [hChart,hQ]
  ext q
  change (∃ x, WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (P x) = q) ↔
    (∃ x, projection Γ (P x) = liftForward Γ l q)
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,(liftForward_bijective Γ l).injective hx⟩

/-- The exact contour proxy can be computed on the finite dictionary's
coherent lift and its original physical labels. Both nearest-leaf
indices retain their own literal addresses. -/
theorem actual_finite_contour_proxy_eq_physical_unit_pair (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (s u : I) :
    let N := t.val.1.numLeaves
    let T := actualFiniteContourLeafTimes N t
    let R := F.realize t
    ∃ i j : Fin (N+1),
      (R.leafLabels i).val.val = finitePhysicalLeafAddressAt t (nearestLeafIndex T s) ∧
      (R.leafLabels j).val.val = finitePhysicalLeafAddressAt t (nearestLeafIndex T u) ∧
      actualFiniteContourProxyDistance F N t s u =
        liftedLabelledUnitProxyDistance R.cusps ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ := by
  intro N T R
  let Γ := (finiteCofiniteGroup F t).val
  let l := finiteStrictLift F t
  let e := liftEquiv Γ l
  have hLeaf (w : I) : ∃ i : Fin (N+1), (R.leafLabels i).val.val =
      finitePhysicalLeafAddressAt t (nearestLeafIndex T w) := by
    obtain ⟨v,hv,hAddr⟩ := finitePhysicalLeafAddressAt_leaf t (nearestLeafIndex T w)
    obtain ⟨i,hi⟩ := R.leafLabels.surjective ⟨v,hv⟩
    exact ⟨i,(congrArg (fun z : {v : Vertex (.inl t.val) // IsLeaf (.inl t.val) v} => z.val.val) hi).trans hAddr⟩
  obtain ⟨i,hi⟩ := hLeaf s
  obtain ⟨j,hj⟩ := hLeaf u
  refine ⟨i,j,hi,hj,?_⟩
  have hS := actual_finite_contour_unit_label_eq_preimage F t s i hi
  have hU := actual_finite_contour_unit_label_eq_preimage F t u j hj
  rw [liftedLabelledUnitProxyDistance_eq_psl]
  unfold actualFiniteContourProxyDistance
  rw [hS,hU]
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    exact ⟨e x,hx,e y,hy,he.trans (lift_distance Γ l x y)⟩
  · rintro ⟨x,hx,y,hy,he⟩
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact ⟨x,hx,y,hy,he.trans (lift_distance Γ l x y).symm⟩

/-- The finite origin-to-nearest-leaf formula on the same coherent
lift used to transfer the two named WP cusp marks. -/
theorem actual_finite_origin_unit_proxy_eq_nearest_label
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (u : I) :
    let N := t.val.1.numLeaves
    let T := actualFiniteContourLeafTimes N t
    let R := F.realize t
    ∃ i : Fin (N+1),
      (R.leafLabels i).val.val = finitePhysicalLeafAddressAt t (nearestLeafIndex T u) ∧
      liftedLabelledUnitProxyDistance R.cusps ⟨N+1,by omega⟩ ⟨i.val,by omega⟩ =
        Real.log (finiteOriginPeriod t R)+actualFiniteContourLeafLabel t (nearestLeafIndex T u)/2 := by
  intro N T R
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  obtain ⟨i,hi,h⟩ := actual_finite_origin_leaf_proxy_formula_at_nearest F t hN u
  refine ⟨i,hi,?_⟩
  rw [liftedLabelledUnitProxyDistance_eq_psl]
  simpa only [installed_dist_eq Γ R.geometry.orbitGeometry] using h

end WP.V5.Brownian.BC
