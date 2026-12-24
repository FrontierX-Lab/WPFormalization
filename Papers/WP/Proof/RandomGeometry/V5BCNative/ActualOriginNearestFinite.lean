import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNearestCore
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicOpenEdgeSites
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAffine

/-! An actual three-site center is unique for its three original poles.
On a compact lift there are only finitely many such triples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The weighted original nearest poles on a compact set of physical centers
all belong to a single finite set of original ideal poles. -/
theorem actual_origin_compact_nearest_poles_finite (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (K : Set ℍ) (hK : IsCompact K) (hKn : K.Nonempty) :
    let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    ∃ T : Set ℂ, T.Finite ∧ ∀ z ∈ K, ∀ a : Γ,
      ActualOriginNearest Γ P z a → originKleinPole (M a) ∈ T := by
  intro M
  let Y (z : ℍ) := (P⁻¹ • z).im
  have hY : Continuous Y := UpperHalfPlane.continuous_im.comp (continuous_const_smul P⁻¹)
  obtain ⟨z₀,_,hy⟩ := hK.exists_isMinOn hKn hY.continuousOn
  let k := Y z₀
  have hk : 0 < k := (P⁻¹ • z₀).im_pos
  have hNorm : Continuous (fun z : ℍ => ‖klein z‖) := continuous_klein.norm
  obtain ⟨z₁,_,hn⟩ := hK.exists_isMaxOn hKn hNorm.continuousOn
  let r := ‖klein z₁‖
  have hr : r < 1 := klein_norm_lt_one z₁
  let ε := k * (1 - r)
  have hε : 0 < ε := mul_pos hk (sub_pos.mpr hr)
  let W := originKleinBoundaryWeight Γ P
  refine ⟨{u | ε ≤ W u},actual_origin_boundary_weight_superlevel_finite Γ P p hp hP ε hε,?_⟩
  intro z hz a ha
  let u := originKleinPole (M a)
  let h := 1 / (M a • z).im
  have hh : 0 < h := one_div_pos.mpr (M a • z).im_pos
  have hScore : h ≤ 1 / Y z := by
    have hA := ha 1
    change h ≤ 1 / ((P⁻¹ * ((1⁻¹ : Γ) : SL(2, ℝ))) • z).im at hA
    simpa only [inv_one,Subgroup.coe_one,mul_one] using hA
  have hH : h ≤ 1 / k := hScore.trans (one_div_le_one_div_of_le hk (hy hz))
  have hεH : ε * h ≤ 1 - r := by
    have ht := mul_le_mul_of_nonneg_left hH hε.le
    have he : ε * (1 / k) = 1 - r := by dsimp only [ε]; field_simp [hk.ne']
    exact ht.trans_eq he
  have hUn : ‖klein z * star u‖ = ‖klein z‖ := by
    rw [norm_mul,Complex.star_def,Complex.norm_conj,originKleinPole_norm,mul_one]
  have hPlane : 1 - r ≤ 1 - (klein z * star u).re :=
    sub_le_sub_left ((Complex.re_le_norm _).trans (hUn.trans_le (hn hz))) 1
  have hDen : 1 ≤ kleinDenom z / z.im := by
    apply (le_div_iff₀ z.im_pos).mpr
    rw [one_mul,kleinDenom]
    nlinarith only [sq_nonneg (z.im - 1),sq_nonneg z.re]
  change ε ≤ W u
  change ε ≤ originKleinBoundaryWeight Γ P (originKleinPole (M a))
  rw [originKleinBoundaryWeight_at_site Γ P p hp hP a,
    ←(originKleinSupportPlane_eq_decoration_iff (M a) z hh).mpr rfl]
  apply (le_div_iff₀ hh).mpr
  exact hεH.trans (hPlane.trans (le_mul_of_one_le_left
    ((sub_nonneg.mpr hr.le).trans hPlane) hDen))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Three distinct original poles nearest at both points force those points
to be equal. Each measured pole stands for its exact original decoration. -/
theorem actual_origin_three_nearest_centers_eq (P : SL(2, ℝ)) (z w : ℍ)
    (M N : Fin 3 → SL(2, ℝ))
    (hM : ∀ i, ∃ a : Γ, M i = P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) ∧ ActualOriginNearest Γ P z a)
    (hN : ∀ i, ∃ a : Γ, N i = P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) ∧ ActualOriginNearest Γ P w a)
    (hPole : ∀ i, originKleinPole (M i) = originKleinPole (N i))
    (hArea : orient (originKleinPole (M 0)) (originKleinPole (M 1))
      (originKleinPole (M 2)) ≠ 0)
    (hWeight : ∀ i, originKleinDecoration (M i) = originKleinDecoration (N i)) :
    z = w := by
  let u (i : Fin 3) := originKleinPole (M i)
  let hz := 1 / (M 0 • z).im
  let hw := 1 / (N 0 • w).im
  have hzP : 0 < hz := one_div_pos.mpr (M 0 • z).im_pos
  have hwP : 0 < hw := one_div_pos.mpr (N 0 • w).im_pos
  have hZ (i : Fin 3) : originKleinSupportPlane z hz (u i) = originKleinDecoration (M i) := by
    apply (originKleinSupportPlane_eq_decoration_iff (M i) z hzP).mpr
    obtain ⟨a,ha,hA⟩ := hM i
    obtain ⟨b,hb,hB⟩ := hM 0
    dsimp only [hz]
    rw [ha,hb]
    exact (hA b).antisymm (hB a)
  have hW (i : Fin 3) : originKleinSupportPlane w hw (u i) = originKleinDecoration (M i) := by
    change originKleinSupportPlane w hw (originKleinPole (M i)) = _
    rw [hPole i,hWeight i]
    apply (originKleinSupportPlane_eq_decoration_iff (N i) w hwP).mpr
    obtain ⟨a,ha,hA⟩ := hN i
    obtain ⟨b,hb,hB⟩ := hN 0
    dsimp only [hw]
    rw [ha,hb]
    exact (hA b).antisymm (hB a)
  have hEq (q : ℂ) : originKleinSupportPlane z hz q = originKleinSupportPlane w hw q := by
    have h := congrFun (originKleinSupportPlane_eq_trianglePlane z hz (u 0) (u 1) (u 2) hArea) q
    have h' := congrFun (originKleinSupportPlane_eq_trianglePlane w hw (u 0) (u 1) (u 2) hArea) q
    rw [hZ 0,hZ 1,hZ 2] at h
    rw [hW 0,hW 1,hW 2] at h'
    exact h.symm.trans h'
  let A := originKleinSupportPlane z hz 0
  have hA : 0 < A := originKleinSupportPlane_pos z hzP 0 (by simp)
  have hZero : (kleinDenom w/w.im)/hw = A := by
    simpa [originKleinSupportPlane,A] using (hEq 0).symm
  have hZero' : (kleinDenom z/z.im)/hz = A := by simp [originKleinSupportPlane,A]
  have hLinear (q : ℂ) :
      A * (1 - (klein z * star q).re) = A * (1 - (klein w * star q).re) := by
    have h := hEq q
    simp only [originKleinSupportPlane,mul_div_right_comm _ _ hz,mul_div_right_comm _ _ hw,
      hZero,hZero'] at h
    exact h
  apply klein_injective
  apply Complex.ext
  · have h := mul_left_cancel₀ hA.ne' (hLinear 1)
    simpa using h
  · have h := mul_left_cancel₀ hA.ne' (hLinear Complex.I)
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_neg,mul_one,zero_sub,neg_neg] at h
    linarith only [h]

set_option maxHeartbeats 1600000 in
-- The finite point cover keeps each ordered pole triple and the original deck witnesses.
/-- Within any compact physical lift, the set with three distinct nearest
original sites is finite. -/
theorem actual_origin_three_nearest_finite_on_compact (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (K : Set ℍ) (hK : IsCompact K) (hKn : K.Nonempty) :
    {z ∈ K | ActualOriginThreeNearest Γ P z}.Finite := by
  classical
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let W := originKleinBoundaryWeight Γ P
  obtain ⟨T,hT,hPole⟩ := actual_origin_compact_nearest_poles_finite Γ P p hp hP K hK hKn
  let : Fintype T := hT.fintype
  let D (v : Fin 3 → T) : Set ℍ :=
    {z | Function.Injective v ∧ ∀ i, ∃ a : Γ,
      v i = originKleinPole (M a) ∧ ActualOriginNearest Γ P z a}
  have hSingle (v : Fin 3 → T) : (D v).Subsingleton := by
    intro z hz w hw
    choose a ha haN using hz.2
    choose b hb hbN using hw.2
    have hSame (i : Fin 3) : originKleinPole (M (a i)) = originKleinPole (M (b i)) :=
      (ha i).symm.trans (hb i)
    have hW (i : Fin 3) : originKleinDecoration (M (a i)) = originKleinDecoration (M (b i)) := by
      have hA : W (originKleinPole (M (a i))) = originKleinDecoration (M (a i)) :=
        originKleinBoundaryWeight_at_site Γ P p hp hP (a i)
      have hB : W (originKleinPole (M (b i))) = originKleinDecoration (M (b i)) :=
        originKleinBoundaryWeight_at_site Γ P p hp hP (b i)
      rw [←hA,←hB,hSame]
    have hNe (i j : Fin 3) (hij : i ≠ j) :
        originKleinPole (M (a i)) ≠ originKleinPole (M (a j)) := by
      intro h
      exact hij (hz.1 (Subtype.ext ((ha i).trans (h.trans (ha j).symm))))
    have hArea : orient (originKleinPole (M (a 0))) (originKleinPole (M (a 1)))
        (originKleinPole (M (a 2))) ≠ 0 := by
      intro he
      obtain h | h := originKlein_ideal_point_on_line (originKleinPole_norm _)
        (originKleinPole_norm _) (originKleinPole_norm _) (hNe 0 1 (by decide)) he
      · exact hNe 2 0 (by decide) h
      · exact hNe 2 1 (by decide) h
    exact actual_origin_three_nearest_centers_eq Γ P z w (M ∘ a) (M ∘ b)
      (fun i => ⟨a i,rfl,haN i⟩) (fun i => ⟨b i,rfl,hbN i⟩) hSame hArea hW
  apply (finite_iUnion (fun v => (hSingle v).finite)).subset
  rintro z ⟨hz,a,b,c,ha,hb,hc,hab,hac,hbc⟩
  let v₀ : T := ⟨originKleinPole (M a),hPole z hz a ha⟩
  let v₁ : T := ⟨originKleinPole (M b),hPole z hz b hb⟩
  let v₂ : T := ⟨originKleinPole (M c),hPole z hz c hc⟩
  let v : Fin 3 → T := ![v₀,v₁,v₂]
  have h₀₁ : v₀ ≠ v₁ := fun h => hab (congrArg Subtype.val h)
  have h₀₂ : v₀ ≠ v₂ := fun h => hac (congrArg Subtype.val h)
  have h₁₂ : v₁ ≠ v₂ := fun h => hbc (congrArg Subtype.val h)
  refine mem_iUnion.mpr ⟨v,?_⟩
  change Function.Injective v ∧ _
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v]
  · intro i
    fin_cases i
    · exact ⟨a,rfl,ha⟩
    · exact ⟨b,rfl,hb⟩
    · exact ⟨c,rfl,hc⟩

/-- The original labelled quotient has only finitely many three-site
centers for its distinguished cusp, with the actual deck quotient. -/
theorem actual_labelled_three_nearest_quotient_finite {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) (i : Fin n) :
    let P := S.atlas.scaling (S.labels i)
    (OrbitSurface.projection S.lift.group ''
      {z : ℍ | ActualOriginThreeNearest S.lift.group P z}).Finite := by
  intro P
  let Γ := S.lift.group
  let _ : DiscreteTopology Γ := S.discrete
  let _ : IsCancelSMul Γ ℍ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  obtain ⟨R,hR,hLift⟩ := actual_labelled_three_nearest_compact_representatives S i
  let K := closedBall UpperHalfPlane.I R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKn : K.Nonempty := ⟨UpperHalfPlane.I,mem_closedBall_self hR.le⟩
  have h := (actual_origin_three_nearest_finite_on_compact Γ P p hp hP K hK hKn).image
    (OrbitSurface.projection Γ)
  apply h.subset
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨g,hg,hG⟩ := hLift z hz
  exact ⟨g • z,⟨hg,hG⟩,OrbitSurface.projection_smul Γ g z⟩

end WP.V5.Brownian.BC
