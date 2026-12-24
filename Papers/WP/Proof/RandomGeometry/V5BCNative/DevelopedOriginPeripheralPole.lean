import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedFrontier
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteMarkAreaKernel

/-! An exact developed ideal cusp pole at each zero of the actual red height. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem parabolic_tile_eq_of_intersects (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (a b : Γ) (z : ℍ)
    (ha : ((a⁻¹:Γ):SL(2,ℝ)) • z ∈ displacementRegion (γ:SL(2,ℝ)) (1/4))
    (hb : ((b⁻¹:Γ):SL(2,ℝ)) • z ∈ displacementRegion (γ:SL(2,ℝ)) (1/4)) :
    (fun z : ℍ => ((a⁻¹:Γ):SL(2,ℝ)) • z) ⁻¹' displacementRegion (γ:SL(2,ℝ)) (1/4) =
      (fun z : ℍ => ((b⁻¹:Γ):SL(2,ℝ)) • z) ⁻¹' displacementRegion (γ:SL(2,ℝ)) (1/4) := by
  let v := ((a⁻¹:Γ):SL(2,ℝ)) • z
  have hv : (((b⁻¹*a:Γ):SL(2,ℝ)) • v) = ((b⁻¹:Γ):SL(2,ℝ)) • z := by
    simp only [v,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,smul_inv_smul]
  have hvB : (((b⁻¹*a:Γ):SL(2,ℝ)) • v) ∈ displacementRegion (γ:SL(2,ℝ)) (1/4) := by
    rw [hv]
    exact hb
  obtain ⟨m,hm⟩ := parabolic_identification_is_power Γ γ hγ.1 hγ.2.1 hγ.2.2 (1/4) le_rfl
    (b⁻¹*a) v ha hvB
  have hM : ((b⁻¹:Γ):SL(2,ℝ)) = (γ:SL(2,ℝ))^m * ((a⁻¹:Γ):SL(2,ℝ)) := by
    have hEq : b⁻¹ = γ^m*a⁻¹ := by rw [←hm,mul_assoc,mul_inv_cancel,mul_one]
    simpa only [Subgroup.coe_mul,Subgroup.coe_zpow] using
      (congrArg (fun b : Γ => (b:SL(2,ℝ))) hEq)
  ext u
  change ((a⁻¹:Γ):SL(2,ℝ)) • u ∈ displacementRegion (γ:SL(2,ℝ)) (1/4) ↔
    ((b⁻¹:Γ):SL(2,ℝ)) • u ∈ displacementRegion (γ:SL(2,ℝ)) (1/4)
  rw [hM,mul_smul,zpow_mem_displacementRegion]

private theorem connected_lift_enters_one_parabolic_tile (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (W : Set ℍ) (hW : IsPreconnected W) (hNonempty : W.Nonempty)
    (hCusp : ∀ z ∈ W, OrbitSurface.projection Γ z ∈ cuspRegion Γ (1/4) γ) :
    ∃ a : Γ, ∀ z ∈ W,
      ((a⁻¹:Γ):SL(2,ℝ)) • z ∈ displacementRegion (γ:SL(2,ℝ)) (1/4) := by
  classical
  let H := displacementRegion (γ:SL(2,ℝ)) (1/4)
  let tile (a : Γ) := (fun z : ℍ => ((a⁻¹:Γ):SL(2,ℝ)) • z) ⁻¹' H
  have hTiles (z : ℍ) (hz : z ∈ W) : ∃ a : Γ, z ∈ tile a := by
    have hMem : OrbitSurface.projection Γ z ∈ OrbitSurface.projection Γ '' H := hCusp z hz
    obtain ⟨v,hv,hProj⟩ := hMem
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ v z).mp hProj
    refine ⟨a,?_⟩
    change ((a⁻¹:Γ):SL(2,ℝ)) • z ∈ H
    have hAz : (a:SL(2,ℝ)) • v = z := ha
    rwa [←hAz,Subgroup.coe_inv,inv_smul_smul]
  obtain ⟨z,hz⟩ := hNonempty
  obtain ⟨a,ha⟩ := hTiles z hz
  let others := ⋃ b : {b : Γ // Disjoint (tile a) (tile b)}, tile b.val
  have hOpen (b : Γ) : IsOpen (tile b) :=
    (isOpen_displacementRegion _ _).preimage (continuous_const_smul _)
  have hDisj : Disjoint (tile a) others := by
    apply Set.disjoint_left.mpr
    intro v hv hopen
    obtain ⟨b,hb⟩ := mem_iUnion.mp hopen
    exact Set.disjoint_left.mp b.property hv hb
  have hCover : W ⊆ tile a ∪ others := by
    intro v hv
    obtain ⟨b,hb⟩ := hTiles v hv
    by_cases hB : Disjoint (tile a) (tile b)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨b,hB⟩,hb⟩)
    · obtain ⟨u,huA,huB⟩ := not_disjoint_iff_nonempty_inter.mp hB
      have hEq : tile a = tile b := parabolic_tile_eq_of_intersects Γ γ hγ a b u huA huB
      left
      rw [hEq]
      exact hb
  have hOthers : IsOpen others := isOpen_iUnion (fun b => hOpen b.val)
  have hHit : (W ∩ tile a).Nonempty := ⟨z,hz,ha⟩
  have hSub : W ⊆ tile a := hW.subset_left_of_subset_union (hOpen a) hOthers hDisj hCover hHit
  exact ⟨a,hSub⟩

private theorem upper_half_vertical_pole (M : SL(2,ℝ)) (x : ℝ) {Y h : ℝ} (hY : 0 < Y)
    (hh : 0 < h) (hHeight : ∀ y, ∀ hy : 0 < y, y < h →
      Y < (M • (⟨⟨x,y⟩,hy⟩:ℍ)).im) : M 1 0 ≠ 0 ∧ M 1 0*x+M 1 1 = 0 := by
  let c := M 1 0
  let d := M 1 1
  have hPole : c*x+d = 0 := by
    by_contra hp
    have hA : 0 < (c*x+d)^2 := by
      rw [←sq_abs]
      exact sq_pos_of_pos (abs_pos.mpr hp)
    let y := min (h/2) (Y*(c*x+d)^2/2)
    have hy : 0 < y := lt_min (half_pos hh) (half_pos (mul_pos hY hA))
    have hSmall : y < h := (min_le_left _ _).trans_lt (half_lt_self hh)
    have hHalf : y ≤ Y*(c*x+d)^2/2 := min_le_right _ _
    let z : ℍ := ⟨⟨x,y⟩,hy⟩
    have h := hHeight y hy hSmall
    let G := Matrix.SpecialLinearGroup.mapGL ℝ M
    change Y < (G • z).im at h
    rw [UpperHalfPlane.im_smul_eq_div_normSq] at h
    change Y < |M.val.det| * z.im / Complex.normSq (UpperHalfPlane.denom G z) at h
    rw [M.property,abs_one,one_mul] at h
    have hDen : Complex.normSq (UpperHalfPlane.denom G z) = (c*x+d)^2+(c*y)^2 := by
      change Complex.normSq (((c:ℂ)*(⟨x,y⟩:ℂ))+(d:ℂ)) = _
      simp only [Complex.normSq_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,Complex.add_im,Complex.mul_im,add_zero,pow_two]
    rw [hDen] at h
    have hD : 0 < (c*x+d)^2+(c*y)^2 := hA.trans_le (le_add_of_nonneg_right (sq_nonneg _))
    have hYden := (lt_div_iff₀ hD).mp h
    have hUpper : Y*(c*x+d)^2 ≤ Y*((c*x+d)^2+(c*y)^2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hY.le
    change Y*((c*x+d)^2+(c*y)^2) < y at hYden
    linarith only [hHalf,hYden,hUpper,mul_pos hY hA]
  refine ⟨?_,hPole⟩
  intro hc
  have hd : M 1 1 = 0 := by simpa only [c,d,hc,zero_mul,zero_add] using hPole
  have hDet := M.property
  rw [Matrix.det_fin_two] at hDet
  change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 at hDet
  simp [hc,hd] at hDet

private theorem originRedHeight_zero_ray_represented_cusp (P : SL(2,ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (x : ℝ) (hx : originRedHeight Γ P x = 0) :
    ∃ γ : Γ, γ ∈ primitiveParabolics Γ ∧ ∃ h : ℝ, 0 < h ∧
      ∀ y : ℝ, ∀ hy : 0 < y, y < h →
        OrbitSurface.projection Γ (P • (⟨⟨x,y⟩,hy⟩:ℍ)) ∈ cuspRegion Γ (1/4) γ := by
  obtain ⟨c,h,hh,hC⟩ := originRedHeight_zero_ray_enters_single_cusp Γ P p hp hForm hArea x hx
  revert hC
  refine Quotient.inductionOn c ?_
  intro γ hC
  exact ⟨γ.val,γ.property,h,hh,hC⟩

private theorem origin_vertical_ray_lift_in_parabolic_tile (P : SL(2,ℝ)) (x h : ℝ) (hh : 0 < h)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hC : ∀ y : ℝ, ∀ hy : 0 < y, y < h →
      OrbitSurface.projection Γ (P • (⟨⟨x,y⟩,hy⟩:ℍ)) ∈ cuspRegion Γ (1/4) γ) :
    ∃ a : Γ, ∀ y : ℝ, ∀ hy : 0 < y, y < h →
      ((a⁻¹:Γ):SL(2,ℝ)) • (P • (⟨⟨x,y⟩,hy⟩:ℍ)) ∈
        displacementRegion (γ:SL(2,ℝ)) (1/4) := by
  let S := Ioo (0:ℝ) h
  let V₀ (y : S) : ℍ := ⟨⟨x,(y:ℝ)⟩,y.property.1⟩
  let V (y : S) := P • V₀ y
  have hV₀ : Continuous V₀ := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (by
    change Continuous (fun y : S => Complex.mk x (y:ℝ))
    have he : (fun y : S => Complex.mk x (y:ℝ)) = (fun y : S => (x:ℂ)+((y:ℝ):ℂ)*Complex.I) := by
      funext y
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [he]
    fun_prop)
  have hV : Continuous V := (isometry_smul ℍ P).continuous.comp hV₀
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo _ _).isPreconnected
  have hW : IsPreconnected (range V) := isPreconnected_range hV
  let y₀ : S := ⟨h/2,half_pos hh,half_lt_self hh⟩
  have hNonempty : (range V).Nonempty := ⟨V y₀,mem_range_self y₀⟩
  have hProj : ∀ z ∈ range V, OrbitSurface.projection Γ z ∈ cuspRegion Γ (1/4) γ := by
    rintro _ ⟨y,rfl⟩
    exact hC y y.property.1 y.property.2
  obtain ⟨a,hA⟩ := connected_lift_enters_one_parabolic_tile Γ γ hγ (range V) hW hNonempty hProj
  refine ⟨a,fun y hy hyh => ?_⟩
  let v : S := ⟨y,hy,hyh⟩
  exact hA (V v) (mem_range_self v)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem origin_vertical_ray_pole_of_parabolic_tile (P : SL(2,ℝ)) (x h : ℝ) (hh : 0<h)
    (γ a : Γ) (B : SL(2,ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hB : inFrame B γ = unipotent q ∨ inFrame B γ = -unipotent q)
    (hA : ∀ y : ℝ, ∀ hy : 0 < y, y < h →
      ((a⁻¹:Γ):SL(2,ℝ)) • (P • (⟨⟨x,y⟩,hy⟩:ℍ)) ∈
        displacementRegion (γ:SL(2,ℝ)) (1/4)) :
    let M := ((a:SL(2,ℝ))*B)⁻¹ * P
    M 1 0 ≠ 0 ∧ M 1 0*x+M 1 1 = 0 := by
  let M := ((a:SL(2,ℝ))*B)⁻¹*P
  let Y := |q|/(2*Real.sinh (1/4))
  have hY : 0 < Y := div_pos (abs_pos.mpr hq)
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by norm_num)))
  apply upper_half_vertical_pole M x hY hh
  intro y hy hyh
  let v : ℍ := ⟨⟨x,y⟩,hy⟩
  have hu := hA y hy hyh
  rw [displacementRegion_horoball B _ q (1/4) (by norm_num) hB] at hu
  obtain ⟨u,hU,hu⟩ := hu
  change B • u = ((a⁻¹:Γ):SL(2,ℝ)) • (P • v) at hu
  have hAct : ((a:SL(2,ℝ))*B) • u = P • v := by
    rw [mul_smul,hu,Subgroup.coe_inv,smul_inv_smul]
  change Y < (M • v).im
  rw [show M = ((a:SL(2,ℝ))*B)⁻¹*P from rfl,mul_smul,←hAct,inv_smul_smul]
  exact hU

/-- Each zero of the genuine red graph has the exact ideal pole of an
original parabolic cusp lift in the same width-one development. -/
theorem originRedHeight_zero_abscissa_is_actual_cusp_pole (P : SL(2,ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (x : ℝ) (hx : originRedHeight Γ P x = 0) :
    ∃ (γ a : Γ) (B : SL(2,ℝ)) (q : ℝ), γ ∈ primitiveParabolics Γ ∧ q ≠ 0 ∧
      (inFrame B γ = unipotent q ∨ inFrame B γ = -unipotent q) ∧
      let M := ((a:SL(2,ℝ))*B)⁻¹ * P
      M 1 0 ≠ 0 ∧ M 1 0*x+M 1 1 = 0 := by
  obtain ⟨γ,hγ,h,hh,hC⟩ := originRedHeight_zero_ray_represented_cusp Γ P p hp hForm hArea x hx
  obtain ⟨a,hA⟩ := origin_vertical_ray_lift_in_parabolic_tile Γ P x h hh γ hγ hC
  obtain ⟨B,q,hq,hB⟩ := exists_nonzero_parabolic_frame Γ γ hγ
  have hPole := origin_vertical_ray_pole_of_parabolic_tile Γ P x h hh γ a B q hq hB hA
  exact ⟨γ,a,B,q,hγ,hq,hB,hPole⟩


open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw in
/-- A zero of the actual finite WP red bottom is an ideal pole of an
original peripheral lift in the fixed physical period. -/
theorem finiteOrigin_actual_red_zero_is_cusp_pole (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (x : ℝ) :
    let R := F.realize t
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    originRedHeight Γ P x = 0 →
    ∃ (γ a : Γ) (B : SL(2,ℝ)) (q : ℝ), γ ∈ primitiveParabolics Γ ∧ q ≠ 0 ∧
      (inFrame B γ = unipotent q ∨ inFrame B γ = -unipotent q) ∧
      let M := ((a:SL(2,ℝ))*B)⁻¹ * P
      M 1 0 ≠ 0 ∧ M 1 0*x+M 1 1 = 0 := by
  intro R Γ P hx
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  let G := finiteCofiniteGroup F t
  have hArea : WP.V5.Local.Representation.area G.val univ = OrbitSurface.area Γ univ := by
    have hPres := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving G.val R.cusps.lift
    have h := hPres.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ] using h.symm
  exact originRedHeight_zero_abscissa_is_actual_cusp_pole Γ P p hp hForm
    (hArea ▸ G.property.2) x hx

end WP.V5.Brownian.BC
