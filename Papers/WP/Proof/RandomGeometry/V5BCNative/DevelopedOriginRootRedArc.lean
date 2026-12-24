import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedFrontier
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOldDelaunayRoot
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningHeadDensity

/-! The original root leaf branch in the actual developed red frontier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.OpeningHead

open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicMargulis

theorem finiteOrigin_old_root_frame_coordinates (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (z : ℍ) :
    let D := (finiteOriginPeriod t R)⁻¹
    let q := (finiteOriginUnitFrame t R)⁻¹ • z
    q.re = -z.re * D / (z.re^2 + z.im^2) ∧
      q.im = D * z.im / (z.re^2 + z.im^2) := by
  intro D q
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  have hP : 0 < finiteOriginPeriod t R := inv_pos.mpr
    (div_pos (by positivity)
      (WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t))
  have hExp : Real.exp (-Real.log (finiteOriginPeriod t R)) = D := by
    rw [Real.exp_neg,Real.exp_log hP]
  change _ ∧ _
  dsimp only [q,finiteOriginUnitFrame]
  rw [mul_inv_rev,inv_inv,mul_smul,diagonal_inv,diagonal_smul]
  obtain ⟨hRe,hIm,_⟩ := root_origin_turn_form z
  constructor
  · simp only [UpperHalfPlane.pos_real_re,hRe,hExp]
    ring
  · simp only [UpperHalfPlane.pos_real_im,hIm,hExp]
    ring

/-- In the original width-one frame, the old root branch is exactly the
physical red frontier above the old root bisector. Both comparisons
range over the same full deck group on the actual finite realization. -/
theorem finiteOrigin_old_root_stem_eq_actual_red_arc (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    let P := finiteOriginUnitFrame t R
    (fun z : ℍ => P⁻¹ • z) '' oldOpeningRootVoronoiStem t R =
      {q : ℍ | q ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
        (P • q).re = 1/2} := by
  intro P
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let l := R.cusps.lift
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
  let D := Real.sqrt 2 / finiteOriginScale t.val
  let left (z : ℍ) := (z.re^2+z.im^2)/(D*z.im)
  let right (z : ℍ) := ((z.re-1)^2+z.im^2)/(D*z.im)
  let level (γ : Deck Γ) (z : ℍ) := 1 / ((a⁻¹*(γ:PSL2)⁻¹) • z).im
  obtain ⟨γ₀,γ₁,hLevel⟩ := old_opening_both_root_origin_levels_mem_deck_orbit t R
  have hD : 0 < D := div_pos (by positivity)
    (WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t)
  have hLeft (z : ℍ) : left z = 1 / (P⁻¹ • z).im := by
    change _ = 1 / ((finiteOriginUnitFrame t R)⁻¹ • z).im
    rw [(finiteOrigin_old_root_frame_coordinates t R z).2]
    change (z.re^2+z.im^2)/(D*z.im) = 1 / ((finiteOriginPeriod t R)⁻¹*z.im/(z.re^2+z.im^2))
    rw [finiteOriginPeriod,inv_inv,div_div_eq_mul_div,one_mul]
  have hAct (z : ℍ) (b : l.group) :
      inFrame P (b : SL(2,ℝ)) • (P⁻¹ • z) =
        P⁻¹ • ((l.equivalence b : PSL2) • z) := by
    unfold inFrame
    rw [mul_smul,mul_smul,smul_inv_smul]
    exact congrArg (fun w : ℍ => P⁻¹ • w) (CoherentLift.lift_action (Deck Γ) l b z).symm
  have hOrbit (z : ℍ) (b : l.group) :
      1 / (inFrame P (b : SL(2,ℝ)) • (P⁻¹ • z)).im =
        level ((l.equivalence b)⁻¹ * γ₀) z := by
    have h₀ : left ((l.equivalence b : PSL2) • z) =
        level γ₀ ((l.equivalence b : PSL2) • z) := (hLevel _).1
    rw [hAct,←hLeft,h₀]
    simp only [level,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_rev,inv_inv,mul_smul]
  have hCell (z : ℍ) : P⁻¹ • z ∈ originHeightCell l.group P ↔
      ∀ γ : Deck Γ, left z ≤ level γ z := by
    constructor
    · intro hz γ
      let b := l.equivalence.symm (γ₀ * γ⁻¹)
      have hb : (l.equivalence b)⁻¹ * γ₀ = γ := by simp [b]
      have h := one_div_le_one_div_of_le (UpperHalfPlane.im_pos _) (hz b)
      rw [←hLeft,hOrbit,hb] at h
      exact h
    · intro hz b
      have h := hz ((l.equivalence b)⁻¹ * γ₀)
      rw [hLeft,←hOrbit] at h
      simpa only [one_div_one_div] using
        one_div_le_one_div_of_le (one_div_pos.mpr (UpperHalfPlane.im_pos _)) h
  have hHalf (z : ℍ) (hz : P⁻¹ • z ∈ originHeightCell l.group P) : z.re ≤ 1/2 := by
    have h := (hCell z).mp hz γ₁
    have h₁ : right z = level γ₁ z := (hLevel z).2
    rw [←h₁] at h
    change (z.re^2+z.im^2)/(D*z.im) ≤ ((z.re-1)^2+z.im^2)/(D*z.im) at h
    have h' := (div_le_div_iff_of_pos_right (mul_pos hD z.im_pos)).mp h
    nlinarith only [h']
  have hFront (z : ℍ) (hz : z.re = 1/2) (hC : P⁻¹ • z ∈ originHeightCell l.group P) :
      P⁻¹ • z ∈ frontier (originHeightCell l.group P) := by
    rw [frontier,(isClosed_originHeightCell l.group P).closure_eq]
    refine ⟨hC,?_⟩
    intro hInt
    let point (x : ℝ) : ℍ := ⟨⟨x,z.im⟩,z.im_pos⟩
    let U := (fun x => P⁻¹ • point x) ⁻¹' interior (originHeightCell l.group P)
    have hPoint : Continuous point := by
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have hU : IsOpen U := isOpen_interior.preimage ((isometry_smul ℍ P⁻¹).continuous.comp hPoint)
    have hUp : z.re ∈ U := by
      have hEq : point z.re = z := UpperHalfPlane.ext_re_im rfl rfl
      exact show P⁻¹ • point z.re ∈ _ from hEq.symm ▸ hInt
    obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hU z.re hUp
    have hx : z.re + ε/2 ∈ Metric.ball z.re ε := by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg (by positivity)]
      exact half_lt_self hε
    have hC' : P⁻¹ • point (z.re + ε/2) ∈ originHeightCell l.group P :=
      interior_subset (hBall hx)
    have hBound := hHalf (point (z.re + ε/2)) hC'
    change z.re + ε/2 ≤ 1/2 at hBound
    linarith only [hBound,hz,hε]
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z.re = 1/2 ∧ (∀ γ : Deck Γ, left z ≤ level γ z) at hz
    exact ⟨hFront z hz.1 ((hCell z).mpr hz.2),by rw [smul_inv_smul]; exact hz.1⟩
  · rintro ⟨hq,hRe⟩
    let z : ℍ := P • q
    have hEq : P⁻¹ • z = q := inv_smul_smul _ _
    have hC : P⁻¹ • z ∈ originHeightCell l.group P := by
      rw [hEq]
      exact (isClosed_originHeightCell l.group P).frontier_subset hq
    exact ⟨z,⟨hRe,(hCell z).mp hC⟩,hEq⟩

/-- The true root red arc occupies the half-open abscissa interval from
its original Voronoi corner to the origin-frame abscissa of the root
cusp. The finite endpoint is included and the ideal endpoint is not. -/
theorem finiteOrigin_old_root_stem_abscissas (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) {v : ℍ}
    (hv : v ∈ oldOpeningRootVoronoiCorner t R) :
    let P := finiteOriginUnitFrame t R
    (fun z : ℍ => (P⁻¹ • z).re) '' oldOpeningRootVoronoiStem t R =
      Ico (P⁻¹ • v).re 0 := by
  intro P
  let D := (finiteOriginPeriod t R)⁻¹
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  have hD : 0 < D := by
    change 0 < ((Real.sqrt 2 / finiteOriginScale t.val)⁻¹)⁻¹
    rw [inv_inv]
    exact div_pos (by positivity)
      (WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t)
  have hvRe : v.re = 1/2 := by
    have hRay := old_opening_root_voronoi_stem_eq_ray t R hN hv
    have hMem : v ∈ oldOpeningRootVoronoiStem t R := by
      rw [hRay]
      exact ⟨rfl,le_rfl⟩
    exact hMem.1
  have hCoord (z : ℍ) (hz : z.re = 1/2) :
      (P⁻¹ • z).re = (-D/2) / (1/4 + z.im^2) := by
    rw [(finiteOrigin_old_root_frame_coordinates t R z).1,hz]
    congr 1 <;> ring
  rw [old_opening_root_voronoi_stem_eq_ray t R hN hv]
  ext x
  constructor
  · rintro ⟨z,⟨hz,hY⟩,rfl⟩
    change (P⁻¹ • z).re ∈ Ico (P⁻¹ • v).re 0
    rw [hCoord v hvRe,hCoord z (hz.trans hvRe)]
    have hzDen : 0 < 1/4 + z.im^2 := by positivity
    have hvDen : 0 < 1/4 + v.im^2 := by positivity
    have hDen : 1/4 + v.im^2 ≤ 1/4 + z.im^2 :=
      by linarith only [pow_le_pow_left₀ v.im_pos.le hY 2]
    have hNeg : -D/2 < 0 := by linarith
    exact ⟨(div_le_div_iff₀ hvDen hzDen).mpr (mul_le_mul_of_nonpos_left hDen hNeg.le),div_neg_of_neg_of_pos hNeg hzDen⟩
  · intro hx
    rw [hCoord v hvRe] at hx
    have hx₁ : (-D/2) / (1/4 + v.im^2) ≤ x := hx.1
    have hx₂ : x < 0 := hx.2
    have hDen : 0 < 1/4 + v.im^2 := by positivity
    have hY₀ := (le_div_iff_of_neg hx₂).mpr (by simpa only [mul_comm] using (div_le_iff₀ hDen).mp hx₁)
    have hY : v.im^2 ≤ (-D/2)/x-1/4 := by linarith only [hY₀]
    let y := Real.sqrt ((-D/2)/x-1/4)
    have hSq : y^2 = (-D/2)/x-1/4 :=
      Real.sq_sqrt ((sq_nonneg v.im).trans hY)
    have hyv : v.im ≤ y := by
      apply (sq_le_sq₀ v.im_pos.le (Real.sqrt_nonneg _)).mp
      rwa [hSq]
    let z : ℍ := ⟨⟨1/2,y⟩,v.im_pos.trans_le hyv⟩
    refine ⟨z,⟨hvRe.symm,hyv⟩,?_⟩
    change (P⁻¹ • z).re = x
    rw [hCoord z rfl]
    change (-D/2)/(1/4+y^2) = x
    apply (div_eq_iff (by positivity : (1/4+y^2:ℝ) ≠ 0)).mpr
    rw [hSq,show (1/4+((-D/2)/x-1/4):ℝ) = (-D/2)/x by ring]
    field_simp [hx₂.ne]

/-- The registered ordinary old root corner determines the horizontal
interval of the corresponding branch of the same actual red frontier. -/
theorem finiteOrigin_actual_root_red_arc_abscissas (hBC : ClassicalBCOldRootDelaunay)
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) :
    let P := finiteOriginUnitFrame t R
    ∃ v ∈ oldOpeningRootVoronoiCorner t R,
      UpperHalfPlane.re '' {q : ℍ | q ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
        (P • q).re = 1/2} = Ico (P⁻¹ • v).re 0 := by
  intro P
  obtain ⟨v,hv⟩ := hBC t R hN
  refine ⟨v,hv,?_⟩
  rw [←finiteOrigin_old_root_stem_eq_actual_red_arc t R,image_image]
  exact finiteOrigin_old_root_stem_abscissas t R hN hv

/-- The finite endpoint of the actual root red arc, expressed directly
through the original root angles and the original cusp period. -/
def finiteOriginRootRedArcStart (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) : ℝ :=
  let angles := openingHeadAngles t.val
  let y := Real.tan ((Real.pi - (angles.1 + angles.2))/2)/2
  (-(finiteOriginPeriod t (F.realize t))⁻¹ / 2) / (1/4 + y^2)

theorem measurable_finiteOriginRootRedArcStart (F : ClassicalFiniteGeometrySource) :
    Measurable (finiteOriginRootRedArcStart F) := by
  let angles (t : StrictFiniteTree 0) := openingHeadAngles t.val
  let y (t : StrictFiniteTree 0) := Real.tan ((Real.pi - ((angles t).1+(angles t).2))/2)/2
  have hA : Measurable angles := openingHeadAngles_measurable.comp measurable_subtype_coe
  have hTan : Measurable Real.tan := by
    rw [show Real.tan = (fun x => Real.sin x / Real.cos x) from funext Real.tan_eq_sin_div_cos]
    exact Real.measurable_sin.div Real.measurable_cos
  have hy : Measurable y :=
    (hTan.comp ((measurable_const.sub (hA.fst.add hA.snd)).div_const 2)).div_const 2
  exact (((measurable_finiteOriginPeriod F).inv.neg).div_const 2).div
    (measurable_const.add (hy.pow_const 2))

/-- The literal red branch at the first root cusp uses the canonical
Borel endpoint on the same original finite realization. -/
theorem finiteOrigin_actual_root_red_arc_borel_abscissas (hBC : ClassicalBCOldRootDelaunay)
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    UpperHalfPlane.re '' {q : ℍ | q ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
      (P • q).re = 1/2} = Ico (finiteOriginRootRedArcStart F t) 0 := by
  intro R P
  obtain ⟨v,hv,hArc⟩ := finiteOrigin_actual_root_red_arc_abscissas hBC t R hN
  have ⟨hRe,hIm⟩ := (old_opening_actual_three_origin_ratios t R hN v).mp ⟨hv.1,hv.2.1⟩
  have hStart : (P⁻¹ • v).re = finiteOriginRootRedArcStart F t := by
    rw [(finiteOrigin_old_root_frame_coordinates t R v).1,hRe,hIm]
    unfold finiteOriginRootRedArcStart
    dsimp only [R]
    congr 1 <;> ring
  rwa [hStart] at hArc

end WP.V5.Brownian.BC.OpeningHead
