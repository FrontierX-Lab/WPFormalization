import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginLeafLabelLower
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourEdgeLabels

/-! The exact finite lower proxy inequality in (70), on the actual
nearest-leaf horocycles and the ordinary contour labels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set
open scoped unitInterval UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Brownian.BC.CodeCoordinates WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint

/-- The signed labels of the two nearest actual original leaves give a
lower bound for the canonical finite proxy, up to fixed unit radii. -/
theorem actual_finite_proxy_nearest_leaf_label_lower
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (s u : I) :
    let N := t.val.1.numLeaves
    let T := actualFiniteContourLeafTimes N t
    let i := nearestLeafIndex T s
    let j := nearestLeafIndex T u
    |actualFiniteContourLeafLabel t i-actualFiniteContourLeafLabel t j|/2 ≤
      actualFiniteContourProxyDistance F N t s u+6 := by
  intro N T i j
  let R := F.realize t
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let l := R.cusps.lift
  let : DiscreteTopology l.group := R.cusps.discrete
  let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let x := actualFiniteContourLeaf N t s
  let y := actualFiniteContourLeaf N t u
  have hLeaf (k : Fin (N+1)) :
      ∃ a : Fin (N+1),
      (R.leafLabels a).val.val = finitePhysicalLeafAddressAt t k := by
    obtain ⟨v,hv,hAddr⟩ := finitePhysicalLeafAddressAt_leaf t k
    obtain ⟨a,ha⟩ := R.leafLabels.surjective ⟨v,hv⟩
    exact ⟨a,(congrArg (fun z : {v : Vertex (.inl t.val) // IsLeaf (.inl t.val) v} => z.val.val) ha).trans hAddr⟩
  obtain ⟨a,ha⟩ := hLeaf i
  obtain ⟨b,hb⟩ := hLeaf j
  have hMem (k a : Fin (N+1)) (h : (R.leafLabels a).val.val = finitePhysicalLeafAddressAt t k) :
      liftForward Γ l (q (finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t k)))
        ∈ cuspUnitHorocycle R.cusps ⟨a.val,by omega⟩ := by
    rw [show liftForward Γ l (q (finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t k))) =
      projection Γ (finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t k)) from rfl]
    rw [←finite_leaf_actual_unit_horocycle t R a,actual_chart_eq_chartAt,h]
    exact ⟨0,rfl⟩
  have hX : liftForward Γ l (q x) ∈ cuspUnitHorocycle R.cusps ⟨a.val,by omega⟩ := hMem i a ha
  have hY : liftForward Γ l (q y) ∈ cuspUnitHorocycle R.cusps ⟨b.val,by omega⟩ := hMem j b hb
  have hLabel (k a : Fin (N+1)) (h : (R.leafLabels a).val.val = finitePhysicalLeafAddressAt t k) :
      incomingLabel (.inl t.val) (R.leafLabels a).val = actualFiniteContourLeafLabel t k := by
    simp only [incomingLabel,actualFiniteContourLeafLabel,h]
  have hLower := actual_finite_leaf_dist_ge_label_gap t R hN a b (q x) (q y) hX hY
  change |incomingLabel (.inl t.val) (R.leafLabels a).val-incomingLabel (.inl t.val) (R.leafLabels b).val|/2 ≤
    dist (q x) (q y)+4 at hLower
  rw [hLabel i a ha,hLabel j b hb,lift_distance Γ l] at hLower
  change |actualFiniteContourLeafLabel t i-actualFiniteContourLeafLabel t j|/2 ≤ orbitDistance Γ x y+4 at hLower
  have hErr := (abs_le.mp (actualFiniteContourProxyDistance_error F N t s u)).2
  change orbitDistance Γ x y-actualFiniteContourProxyDistance F N t s u ≤ 2 at hErr
  linarith only [hLower,hErr]

end WP.V5.Brownian.BC
