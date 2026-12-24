import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginLeafHorocycleHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginWidthBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles

/-! BC (66) on the actual old origin cusp and every actual ordinary
labelled horocycle, in the root-zero gauge of the finite tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Stage1.CuspFourier

/-- In the original realized quotient the infimum between the two true
unit horocycles is attained on a vertical lift, at the precise leaf
label height. The width in this formula is in the same root-zero gauge
as the labels. Rescaling the entire development by half the minimum
label gives the minimum-label version of BC (66). -/
theorem actual_finite_origin_leaf_horocycle_distance (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (j : Fin (t.val.1.numLeaves+1)) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    letI : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    sInf {p : ℝ | ∃ x ∈ cuspUnitHorocycle R.cusps i,
      ∃ y ∈ cuspUnitHorocycle R.cusps ⟨j.val,by omega⟩, p = dist x y} =
      Real.log (finiteOriginPeriod t R) + incomingLabel (.inl t.val) (R.leafLabels j).val / 2 := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ i
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let k : Fin (t.val.1.numLeaves+2) := ⟨j.val,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels i)
  let B := R.cusps.atlas.scaling (R.cusps.labels k)
  let b := R.cusps.atlas.generator (R.cusps.labels k)
  let a := R.cusps.atlas.generator (R.cusps.labels i)
  let v := (R.leafLabels j).val
  let S := finiteOriginKleinChart t R v
  let s := Real.sqrt 2/(finiteOriginScale t.val * incomingLambda (.inl t.val) v)
  let e := liftIsometryEquiv Γ R.cusps.lift R.geometry.orbitGeometry
  let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
  let h (r : ℝ) : ℍ := ⟨⟨r,1⟩,one_pos⟩
  let M (d : Δ) := A⁻¹*((d⁻¹:Δ):SL(2,ℝ))*S
  have hS : (QuotientGroup.mk S:PSL2) = R.geometry.atlas.chart v := finiteOriginKleinChart_mk t R v
  obtain ⟨hBound,d,z,hz,hAt⟩ := actual_finite_leaf_horocycle_origin_height t R hN j
  change (M d • z).im = s at hAt
  have hAtlas : (B⁻¹ • (S • z)).im = z.im := by
    have he := actual_finite_leaf_cusp_frame_height_eq t R j (S • z)
    change (B⁻¹ • (S • z)).im = ((R.geometry.atlas.chart v)⁻¹ • (S • z)).im at he
    rw [←hS,←QuotientGroup.mk_inv,mk_smul,inv_smul_smul] at he
    exact he
  have hGen (l : Fin (t.val.1.numLeaves+2)) :
      R.cusps.lift.equivalence (R.cusps.atlas.generator (R.cusps.labels l)) =
        R.cusps.peripheral.generator l := Subtype.ext (R.cusps.generator_eq l).symm
  have hKi : k ≠ i := by
    intro he
    have h := congrArg Fin.val he
    dsimp only [k,i] at h
    omega
  have hDistinct : ¬ ∃ c : Δ, a = c*b*c⁻¹ ∨ a = c*b⁻¹*c⁻¹ := by
    rintro ⟨c,he | he⟩
    · exact R.cusps.peripheral.distinct k i hKi ⟨R.cusps.lift.equivalence c,Or.inl
        (by simpa only [a,b,map_mul,map_inv,hGen] using congrArg R.cusps.lift.equivalence he)⟩
    · exact R.cusps.peripheral.distinct k i hKi ⟨R.cusps.lift.equivalence c,Or.inr
        (by simpa only [a,b,map_mul,map_inv,hGen] using congrArg R.cusps.lift.equivalence he)⟩
  have hs : 0 < s := div_pos (Real.sqrt_pos.mpr (by norm_num))
    (mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t) (Real.exp_pos _))
  have hsOne : s ≤ 1 := by
    have he := actual_unit_cusp_distinct_translate_height Δ B A b a d⁻¹
      (atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels k))
      (atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels i))
      (atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels k))
      (atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels i)) hDistinct (B⁻¹ • (S • z))
    rw [hAtlas,hz,inv_one] at he
    have hLeft : (A⁻¹ * ((d⁻¹:Δ):SL(2,ℝ)) * B) • (B⁻¹ • (S • z)) = M d • z := by
      simp only [M,mul_smul,smul_inv_smul]
    rwa [hLeft,hAt] at he
  have hRead (T : SL(2,ℝ)) (w : ℍ) :
      e (q (T • w)) = projection Γ ((QuotientGroup.mk T:PSL2) • w) := by
    change projection Γ (T • w) = _
    rw [mk_smul]
  have hRoot : cuspUnitHorocycle R.cusps i = range (fun r => e (q (A • h r))) := by
    rfl
  have hLeaf : cuspUnitHorocycle R.cusps k = range (fun r => e (q (S • h r))) := by
    rw [←finite_leaf_actual_unit_horocycle t R j]
    congr 1
    funext r
    rw [hRead,hS]
  have hLog : -Real.log s = Real.log (finiteOriginPeriod t R) + incomingLabel (.inl t.val) v/2 := by
    let D := finiteOriginScale t.val
    have hD : 0 < D := OriginLevelDictionary.actual_finiteOriginScale_positive t
    have hTwo : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
    let l := incomingLabel (.inl t.val) v / 2
    change -Real.log (Real.sqrt 2/(D*Real.exp l)) = Real.log ((Real.sqrt 2/D)⁻¹)+l
    rw [Real.log_div hTwo.ne' (mul_ne_zero hD.ne' (Real.exp_ne_zero _)),
      Real.log_inv,Real.log_div hTwo.ne' hD.ne',Real.log_mul hD.ne' (Real.exp_ne_zero _),Real.log_exp]
    ring
  change sInf {p : ℝ | ∃ x ∈ cuspUnitHorocycle R.cusps i,
    ∃ y ∈ cuspUnitHorocycle R.cusps k, p = dist x y} = _
  rw [hRoot,hLeaf,←hLog]
  let W : Set ℝ := {p | ∃ x ∈ range (fun r => e (q (A • h r))),
    ∃ y ∈ range (fun r => e (q (S • h r))), p = dist x y}
  change sInf W = -Real.log s
  have hBelow (r u : ℝ) : -Real.log s ≤ dist (e (q (A • h r))) (e (q (S • h u))) := by
    obtain ⟨c,hC⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.exists_dist_projection_eq Δ
      (A • h r) (S • h u)
    have hMove : A • (M c⁻¹ • h u) = c • (S • h u) := by
      change A • ((A⁻¹*(((c⁻¹)⁻¹:Δ):SL(2,ℝ))*S) • h u) = (c:SL(2,ℝ)) • (S • h u)
      simp only [inv_inv,mul_smul,smul_inv_smul]
    rw [e.isometry.dist_eq,show dist (q (A • h r)) (q (S • h u)) = _ from hC,
      ←hMove,(isometry_smul ℍ A).dist_eq]
    have hLe : (M c⁻¹ • h u).im ≤ s := hBound c⁻¹ (h u) rfl
    have hMetric := UpperHalfPlane.dist_log_im_le (h r) (M c⁻¹ • h u)
    rw [Real.dist_eq,show (h r).im = 1 from rfl,Real.log_one,zero_sub] at hMetric
    exact (neg_le_neg (Real.log_le_log (M c⁻¹ • h u).im_pos hLe)).trans
      ((le_abs_self _).trans hMetric)
  let w := M d • z
  have hzRep : h z.re = z := UpperHalfPlane.ext_re_im rfl hz.symm
  have hMove : A • w = (d⁻¹:Δ) • (S • z) := by
    change A • ((A⁻¹*((d⁻¹ : Δ):SL(2,ℝ))*S) • z) = (((d⁻¹:Δ):SL(2,ℝ)) • (S • z))
    simp only [mul_smul,smul_inv_smul]
  have hQ : q (A • w) = q (S • z) := by
    rw [hMove]
    exact WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ d⁻¹ (S • z)
  have hUp : dist (e (q (A • h w.re))) (e (q (S • z))) ≤ -Real.log s := by
    rw [e.isometry.dist_eq,←hQ]
    refine (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le Δ _ _).trans_eq ?_
    rw [(isometry_smul ℍ A).dist_eq,UpperHalfPlane.dist_of_re_eq (show (h w.re).re=w.re from rfl),
      Real.dist_eq,show (h w.re).im=1 from rfl,show w.im=s from hAt,
      Real.log_one,zero_sub,abs_of_nonneg (neg_nonneg.mpr (Real.log_nonpos hs.le hsOne))]
  let p := dist (e (q (A • h w.re))) (e (q (S • z)))
  have hp : p ∈ W := ⟨_,mem_range_self _,_,
    ⟨z.re,congrArg (fun y => e (q (S • y))) hzRep⟩,rfl⟩
  have hBdd : BddBelow W := ⟨0,by rintro _ ⟨_,_,_,_,rfl⟩; exact dist_nonneg⟩
  apply le_antisymm ((csInf_le hBdd hp).trans hUp)
  apply le_csInf ⟨p,hp⟩
  rintro _ ⟨_,⟨r,rfl⟩,_,⟨u,rfl⟩,rfl⟩
  exact hBelow r u

end WP.V5.Brownian.BC
