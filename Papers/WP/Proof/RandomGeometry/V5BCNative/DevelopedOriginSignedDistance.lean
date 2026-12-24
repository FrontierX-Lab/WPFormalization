import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedFrontier
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginCactusProposal.Horocycles
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The literal signed distance on the original quotient agrees with the
height of its maximal origin lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem originHeightCell_abs_log_le (P : SL(2,ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (z : ℍ) (hz : z ∈ originHeightCell Γ P) (a : Γ) :
    |Real.log z.im| ≤ |Real.log (inFrame P (a:SL(2,ℝ)) • z).im| := by
  let w := inFrame P (a:SL(2,ℝ)) • z
  by_cases hY : 1 < z.im
  · by_cases ha : a ∈ Subgroup.zpowers p
    · obtain ⟨n,rfl⟩ := ha
      have he := framed_parabolic_zpow P p 1 hForm n z
      rw [mul_one] at he
      change |Real.log z.im| ≤ |Real.log
        ((P⁻¹ * (((p^n:Γ):SL(2,ℝ))) * P) • z).im|
      rw [mul_smul,mul_smul,Subgroup.coe_zpow,he,inv_smul_smul,UpperHalfPlane.vadd_im]
    · have hW : w.im ≤ z.im⁻¹ := actual_unit_cusp_other_translate_height Γ P p a hp hForm ha z
      have hLog := Real.log_le_log w.im_pos hW
      rw [Real.log_inv] at hLog
      have hYlog := Real.log_pos hY
      change |Real.log z.im| ≤ |Real.log w.im|
      rw [abs_of_nonneg hYlog.le,abs_of_nonpos (hLog.trans (neg_nonpos.mpr hYlog.le))]
      linarith only [hLog]
  · have hY' : z.im ≤ 1 := le_of_not_gt hY
    have hW : w.im ≤ z.im := hz a
    change |Real.log z.im| ≤ |Real.log w.im|
    rw [abs_of_nonpos (Real.log_nonpos z.im_pos.le hY'),
      abs_of_nonpos (Real.log_nonpos w.im_pos.le (hW.trans hY'))]
    exact neg_le_neg (Real.log_le_log w.im_pos hW)

/-- The original unit horocycle is exactly `abs (log height)` from its
maximal origin lift, and the quotient point is inside the original cusp
precisely when that lift is above height one. -/
theorem originHeightCell_actual_horocycle_distance (P : SL(2,ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (z : ℍ) (hz : z ∈ originHeightCell Γ P) :
    let q (u : ℍ) := OrbitSurface.projection Γ (P • u)
    let H := q '' {u : ℍ | u.im = 1}
    let U := q '' {u : ℍ | 1 < u.im}
    (q z ∈ U ↔ 1 < z.im) ∧ infDist (q z) H = |Real.log z.im| := by
  intro q H U
  have hAct (a : Γ) : P • (inFrame P (a:SL(2,ℝ)) • z) = a • (P • z) := by
    change P • ((P⁻¹*(a:SL(2,ℝ))*P) • z) = (a:SL(2,ℝ)) • (P • z)
    rw [mul_smul,mul_smul,smul_inv_smul]
  have hInside : q z ∈ U ↔ 1 < z.im := by
    constructor
    · rintro ⟨u,hu,hEq⟩
      obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ (P • z) (P • u)).mp hEq.symm
      have hd : inFrame P (a:SL(2,ℝ)) • z = u := by
        apply (MulAction.injective P)
        exact (hAct a).trans ha
      have hh := hz a
      rw [hd] at hh
      exact hu.trans_le hh
    · intro hZ
      exact ⟨z,hZ,rfl⟩
  let u : ℍ := ⟨⟨z.re,1⟩,one_pos⟩
  have hu : q u ∈ H := ⟨u,rfl,rfl⟩
  have hUp : infDist (q z) H ≤ |Real.log z.im| := by
    calc
      infDist (q z) H ≤ dist (q z) (q u) := infDist_le_dist_of_mem hu
      _ ≤ dist (P • z) (P • u) := OrbitSurface.dist_projection_le Γ _ _
      _ = dist z u := (isometry_smul ℍ P).dist_eq _ _
      _ = |Real.log z.im| := by
        rw [UpperHalfPlane.dist_of_re_eq (show z.re = u.re from rfl),Real.dist_eq,
          show u.im = 1 from rfl,Real.log_one,sub_zero]
  refine ⟨hInside,le_antisymm hUp ?_⟩
  apply (le_infDist ⟨q u,hu⟩).mpr
  rintro _ ⟨v,hV,rfl⟩
  obtain ⟨a,ha⟩ := OrbitSurface.exists_dist_projection_eq Γ (P • v) (P • z)
  have hDist : dist (q v) (q z) = dist v (inFrame P (a:SL(2,ℝ)) • z) := by
    change dist (OrbitSurface.projection Γ (P • v)) (OrbitSurface.projection Γ (P • z)) = _
    rw [ha,←hAct,(isometry_smul ℍ P).dist_eq]
  rw [dist_comm (q z) (q v),hDist]
  change v.im = 1 at hV
  have hLog := UpperHalfPlane.dist_log_im_le v (inFrame P (a:SL(2,ℝ)) • z)
  rw [Real.dist_eq,hV,Real.log_one,zero_sub,abs_neg] at hLog
  exact (originHeightCell_abs_log_le Γ P p hp hForm z hz a).trans hLog

open Common WP.V5.Brownian.BC.Geometry OriginCactusProposal in
open WP.V5.Local WP.V5.Local.Representation in
open WP.V5.Stage1.CuspFourier WP.V5.Task2.CriticalMoving.Joint in
/-- The original finite signed distance is the negative log height of a
nearest lift in its own labelled atlas, using the same physical quotient. -/
theorem actual_finiteSignedOriginDistance_eq_log_height
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (x : GluedSurface (.inl t.val) R.geometry.regular.metric) (z : ℍ) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    z ∈ originHeightCell R.cusps.lift.group A →
    R.geometry.isometry x = projection Γ ((QuotientGroup.mk A : PSL2) • z) →
    finiteSignedOriginDistance t.val R x = -Real.log z.im := by
  intro Γ i A hz hx
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
  let p := R.cusps.atlas.generator (R.cusps.labels i)
  let q (u : ℍ) := OrbitSurface.projection Δ (A • u)
  let H := q '' {u : ℍ | u.im = 1}
  let U := q '' {u : ℍ | 1 < u.im}
  let e := liftIsometryEquiv Γ R.cusps.lift R.geometry.orbitGeometry
  have hE (u : ℍ) : e (q u) = projection Γ ((QuotientGroup.mk A : PSL2) • u) := by
    change projection Γ (A • u) = projection Γ ((QuotientGroup.mk A : PSL2) • u)
    rw [mk_smul]
  have hX : R.geometry.isometry x = e (q z) := hx.trans (hE z).symm
  have hN := originHeightCell_actual_horocycle_distance Δ A p
    (atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels i))
    (atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels i)) z hz
  have hIn : q z ∈ U ↔ 1 < z.im := hN.1
  have hH : infDist (q z) H = |Real.log z.im| := hN.2
  have hEHor : e '' H = cuspUnitHorocycle R.cusps i := by
    ext y
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      change u.im = 1 at hu
      let v : ℍ := ⟨⟨u.re,1⟩,one_pos⟩
      have hSame : v = u := UpperHalfPlane.ext (Complex.ext rfl hu.symm)
      exact ⟨u.re,(congrArg (fun w : ℍ => projection Γ ((QuotientGroup.mk A:PSL2) • w))
        hSame).trans (hE u).symm⟩
    · rintro ⟨r,rfl⟩
      let u : ℍ := ⟨⟨r,1⟩,one_pos⟩
      exact ⟨q u,⟨u,rfl,rfl⟩,hE u⟩
  have hEU : e '' U = unitCuspRegion R.cusps i := by
    ext y
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
      exact ⟨u,hu,(hE u).symm⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨q u,⟨u,hu,rfl⟩,hE u⟩
  have hHor : R.geometry.isometry '' finiteUnitOriginHorocycle t.val R = cuspUnitHorocycle R.cusps i := by
    unfold finiteUnitOriginHorocycle
    exact R.geometry.isometry.surjective.image_preimage _
  have hDist : infDist x (finiteUnitOriginHorocycle t.val R) = |Real.log z.im| := by
    calc
      _ = infDist (R.geometry.isometry x) (R.geometry.isometry '' finiteUnitOriginHorocycle t.val R) :=
        (Metric.infDist_image R.geometry.isometry.isometry).symm
      _ = infDist (e (q z)) (e '' H) := by rw [hX,hHor,hEHor]
      _ = _ := (Metric.infDist_image e.isometry).trans hH
  have hRegion : x ∈ finiteOriginRegion t.val R ↔ 1 < z.im := by
    change R.geometry.isometry x ∈ unitCuspRegion R.cusps i ↔ _
    rw [hX,←hEU,←hIn]
    constructor
    · rintro ⟨w,hw,hW⟩
      exact e.injective hW ▸ hw
    · intro h
      exact ⟨q z,h,rfl⟩
  unfold finiteSignedOriginDistance
  rw [hDist]
  split_ifs with hxU
  · rw [abs_of_nonneg (Real.log_pos (hRegion.mp hxU)).le]
  · exact abs_of_nonpos (Real.log_nonpos z.im_pos.le (le_of_not_gt (fun h => hxU (hRegion.mpr h))))

end WP.V5.Brownian.BC
