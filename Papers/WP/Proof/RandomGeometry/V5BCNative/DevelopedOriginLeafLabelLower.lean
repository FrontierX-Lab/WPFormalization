import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginLeafHorocycleDistance

/-! The finite uniform lower bound behind the first inequality of BC (70). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint

/-- For any two points on the actual labelled unit leaf horocycles, the
root-gauge labels give the finite lower bound for their ambient distance.
The additive constant accounts for using the same reference point on the
origin horocycle for both applications of the exact distance formula. -/
theorem actual_finite_leaf_dist_ge_label_gap (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (i j : Fin (t.val.1.numLeaves+1)) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let l := R.cusps.lift
    letI : DiscreteTopology l.group := R.cusps.discrete
    letI : IsCancelSMul l.group ℍ := R.cusps.free
    let Q := WP.Geometry.HyperbolicModel.OrbitSurface l.group
    let v := (R.leafLabels i).val
    let w := (R.leafLabels j).val
    ∀ x y : Q,
      liftForward Γ l x ∈ cuspUnitHorocycle R.cusps ⟨i.val,by omega⟩ →
      liftForward Γ l y ∈ cuspUnitHorocycle R.cusps ⟨j.val,by omega⟩ →
      |incomingLabel (.inl t.val) v-incomingLabel (.inl t.val) w|/2 ≤ dist x y+4 := by
  intro Γ l Q v w x y hx hy
  let : DiscreteTopology l.group := R.cusps.discrete
  let : IsCancelSMul l.group ℍ := R.cusps.free
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
  let e := liftIsometryEquiv Γ l R.geometry.orbitGeometry
  let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let root : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels root)
  let b := q (A • UpperHalfPlane.I)
  have hb : liftForward Γ l b ∈ cuspUnitHorocycle R.cusps root := by
    exact ⟨0,rfl⟩
  have hCompare (k : Fin (t.val.1.numLeaves+1)) (z : Q)
      (hz : liftForward Γ l z ∈ cuspUnitHorocycle R.cusps ⟨k.val,by omega⟩) :
      |dist b z - (Real.log (finiteOriginPeriod t R) +
        incomingLabel (.inl t.val) (R.leafLabels k).val/2)| ≤ 2 := by
    let K : Fin (t.val.1.numLeaves+2) := ⟨k.val,by omega⟩
    let X := liftForward Γ l ⁻¹' cuspUnitHorocycle R.cusps root
    let Y := liftForward Γ l ⁻¹' cuspUnitHorocycle R.cusps K
    let W := {r : ℝ | ∃ u ∈ X, ∃ v ∈ Y, r = dist u v}
    let V := {r : ℝ | ∃ u ∈ cuspUnitHorocycle R.cusps root,
      ∃ v ∈ cuspUnitHorocycle R.cusps K, r = dist u v}
    have hVW : W = V := by
      ext r
      constructor
      · rintro ⟨u,hu,v,hv,he⟩
        exact ⟨e u,hu,e v,hv,he.trans (e.isometry.dist_eq _ _).symm⟩
      · rintro ⟨u₀,hu,v₀,hv,he⟩
        obtain ⟨u,rfl⟩ := e.surjective u₀
        obtain ⟨v,rfl⟩ := e.surjective v₀
        exact ⟨u,hu,v,hv,he.trans (e.isometry.dist_eq _ _)⟩
    have he := actual_labelled_unit_horocycle_proxy_distance_error R.cusps l root K b z hb hz
    change |dist b z - sInf W| ≤ 2 at he
    rw [hVW] at he
    have hDist := actual_finite_origin_leaf_horocycle_distance t R hN k
    change sInf V = _ at hDist
    rwa [hDist] at he
  have hx' := hCompare i x hx
  have hy' := hCompare j y hy
  let a := Real.log (finiteOriginPeriod t R) + incomingLabel (.inl t.val) v / 2
  let c := Real.log (finiteOriginPeriod t R) + incomingLabel (.inl t.val) w / 2
  have hScale : |incomingLabel (.inl t.val) v-incomingLabel (.inl t.val) w|/2 = |a-c| := by
    calc
      _ = |(incomingLabel (.inl t.val) v-incomingLabel (.inl t.val) w)/2| := by
        rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      _ = _ := by
        congr 1
        dsimp only [a,c]
        ring
  rw [hScale]
  change |dist b x-a| ≤ 2 at hx'
  change |dist b y-c| ≤ 2 at hy'
  have hBetween : |dist b x-dist b y| ≤ dist x y := by
    simpa only [dist_comm x b,dist_comm y b] using abs_dist_sub_le x y b
  apply abs_le.mpr
  rcases abs_le.mp hx' with ⟨hxL,hxU⟩
  rcases abs_le.mp hy' with ⟨hyL,hyU⟩
  rcases abs_le.mp hBetween with ⟨hBL,hBU⟩
  constructor <;> linarith only [hxL,hxU,hyL,hyU,hBL,hBU]

end WP.V5.Brownian.BC
