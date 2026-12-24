import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginAllLeafStems
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedContinuity

/-! Every original folded leaf's terminal ray is one actual physical red
semicircle in the original width-one frame. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC.CyclicReroot

open Common WP.V5.Brownian.BC.Geometry OpeningHead VertexRoot
open WP.V5.Local WP.V5.Local.Representation

private def leafArcVerticalQuadratic (A : SL(2,ℝ)) (x y : ℝ) : ℝ :=
  (A 1 0*x+A 1 1)^2 + (A 1 0)^2*y^2

private theorem leafArcVerticalQuadratic_eq_normSq (A : SL(2,ℝ)) (z : ℍ) :
    leafArcVerticalQuadratic A z.re z.im =
      Complex.normSq (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ A) z) := by
  change (A 1 0*z.re+A 1 1)^2+(A 1 0)^2*z.im^2 =
    Complex.normSq ((A 1 0:ℂ)*(z:ℂ)+(A 1 1:ℂ))
  simp only [Complex.normSq_apply,Complex.add_im,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,pow_two,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  ring

private theorem leafArcHeight (A : SL(2,ℝ)) (z : ℍ) :
    (A • z).im = z.im / leafArcVerticalQuadratic A z.re z.im := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  change (G • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq,leafArcVerticalQuadratic_eq_normSq]
  change |A.val.det| * _ / _ = _
  rw [A.property,abs_one,one_mul]

private theorem leafArcHeight_eq_iff_quadratic (A B : SL(2,ℝ)) (z : ℍ) :
    (A • z).im = (B • z).im ↔
      leafArcVerticalQuadratic A z.re z.im = leafArcVerticalQuadratic B z.re z.im := by
  have hA : leafArcVerticalQuadratic A z.re z.im ≠ 0 := by
    rw [leafArcVerticalQuadratic_eq_normSq]
    exact (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero _ _)).ne'
  have hB : leafArcVerticalQuadratic B z.re z.im ≠ 0 := by
    rw [leafArcVerticalQuadratic_eq_normSq]
    exact (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero _ _)).ne'
  rw [leafArcHeight,leafArcHeight,div_eq_div_iff hA hB]
  constructor
  · intro h
    exact (mul_left_cancel₀ z.im_pos.ne' h).symm
  · intro h
    rw [h]

private theorem leafArcVerticalQuadratic_eq_everywhere (A B : SL(2,ℝ)) (x y₁ y₂ : ℝ)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hy : y₁ ≠ y₂)
    (h₁ : leafArcVerticalQuadratic A x y₁ = leafArcVerticalQuadratic B x y₁)
    (h₂ : leafArcVerticalQuadratic A x y₂ = leafArcVerticalQuadratic B x y₂) :
    ∀ y : ℝ, leafArcVerticalQuadratic A x y = leafArcVerticalQuadratic B x y := by
  have hSq : y₁^2-y₂^2 ≠ 0 := fun he =>
    hy ((sq_eq_sq₀ hy₁.le hy₂.le).mp (sub_eq_zero.mp he))
  have hMul : ((A 1 0)^2-(B 1 0)^2)*(y₁^2-y₂^2) = 0 := by
    unfold leafArcVerticalQuadratic at h₁ h₂
    linear_combination h₁-h₂
  have hSame : (A 1 0)^2 = (B 1 0)^2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right hSq)
  have hShift : (A 1 0*x+A 1 1)^2 = (B 1 0*x+B 1 1)^2 := by
    unfold leafArcVerticalQuadratic at h₁
    rw [hSame] at h₁
    exact add_right_cancel h₁
  intro y
  unfold leafArcVerticalQuadratic
  rw [hSame,hShift]

private theorem on_actual_frontier_vertical_arc_has_one_comparison
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (M : SL(2,ℝ))
    (x Y : ℝ) (hY : 0 < Y)
    (hArc : ∀ z : ℍ, z.re = x → Y ≤ z.im →
      M • z ∈ frontier (originHeightCell R.cusps.lift.group (finiteOriginUnitFrame t R))) :
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    ∃ b : Γ, let B := inFrame P (b:SL(2,ℝ))
      B 1 0 ≠ 0 ∧ ∀ z : ℍ, z.re = x → (B • (M • z)).im = (M • z).im := by
  intro Γ P
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  let B (b : Γ) := inFrame P (b:SL(2,ℝ))
  let E (b : Γ) := {y : ℝ | y ∈ Ioo Y (Y+1) ∧ B b 1 0 ≠ 0 ∧
    leafArcVerticalQuadratic (B b*M) x y = leafArcVerticalQuadratic M x y}
  have hCover : Ioo Y (Y+1) ⊆ ⋃ b : Γ, E b := by
    intro y hy
    let z : ℍ := ⟨⟨x,y⟩,hY.trans hy.1⟩
    obtain ⟨_,b,hb,hTie⟩ := (finiteOrigin_actual_red_frontier_iff_deck_tie t R (M • z)).mp
      (hArc z rfl hy.1.le)
    refine mem_iUnion.mpr ⟨b,hy,hb,?_⟩
    have he : ((B b*M) • z).im = (M • z).im := by rwa [mul_smul]
    exact (leafArcHeight_eq_iff_quadratic _ _ z).mp he
  have hOne : ∃ b : Γ, B b 1 0 ≠ 0 ∧ ∀ y : ℝ,
      leafArcVerticalQuadratic (B b*M) x y = leafArcVerticalQuadratic M x y := by
    by_contra hNone
    have hCount (b : Γ) : (E b).Countable := by
      apply Set.Subsingleton.countable
      intro y₁ h₁ y₂ h₂
      by_contra hy
      apply hNone
      exact ⟨b,h₁.2.1,leafArcVerticalQuadratic_eq_everywhere _ _ x y₁ y₂
        (hY.trans h₁.1.1) (hY.trans h₂.1.1) hy h₁.2.2 h₂.2.2⟩
    have hNull := ((Set.countable_iUnion hCount).mono hCover).measure_zero volume
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hNull
    linarith only [hNull]
  obtain ⟨b,hb,hEvery⟩ := hOne
  refine ⟨b,hb,fun z hz => ?_⟩
  rw [←mul_smul]
  apply (leafArcHeight_eq_iff_quadratic _ _ z).mpr
  rw [hz]
  exact hEvery z.im

/-- On each original folded terminal leaf, a single pair of actual deck
lifts describes the whole red arc. The bisector equation is in the same
physical unit origin frame as the original area law. -/
theorem actual_finiteLeaf_terminal_ray_single_deck_circle
    (hBC : ClassicalBCOldRootDelaunay) (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (i : LeafIndex t.val.1) :
    let R := F.realize t
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let P := finiteOriginUnitFrame t R
    let v := actualLeafVertex t.val i
    ∃ (a : Deck Γ) (b : R.cusps.lift.group) (Y : ℝ),
      let B := inFrame P (b:SL(2,ℝ))
      0 < Y ∧ B 1 0 ≠ 0 ∧ ∀ z : ℍ, z.re = 1/2 → Y ≤ z.im →
        let w := P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart v • z))
        w ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
          (B 1 0*w.re+B 1 1)^2 + (B 1 0*w.im)^2 = 1 := by
  intro R Γ P v
  obtain ⟨a,Y,hY,hRay⟩ := actual_finiteLeaf_terminal_ray_fixed_origin_deck hBC F t hN i
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (a:PSL2)
  obtain ⟨C,hC⟩ := QuotientGroup.mk_surjective (R.geometry.atlas.chart v)
  let M := P⁻¹*A*C
  have hMap (z : ℍ) : M • z = P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart v • z)) := by
    rw [←hA,←hC,mk_smul,mk_smul]
    simp only [M,mul_smul]
  obtain ⟨b,hb,hTie⟩ := on_actual_frontier_vertical_arc_has_one_comparison t R M (1/2) Y hY
    (fun z hz hZ => hMap z ▸ hRay z hz hZ)
  let B := inFrame P (b:SL(2,ℝ))
  refine ⟨a,b,Y,hY,hb,fun z hz hZ => ?_⟩
  let w := P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart v • z))
  refine ⟨hRay z hz hZ,?_⟩
  have he : (B • w).im = w.im := by
    rw [show w = M • z from (hMap z).symm]
    exact hTie z hz
  rw [leafArcHeight] at he
  have hNe : leafArcVerticalQuadratic B w.re w.im ≠ 0 := by
    rw [leafArcVerticalQuadratic_eq_normSq]
    exact (Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero _ _)).ne'
  have hQ : leafArcVerticalQuadratic B w.re w.im = 1 := by
    have h := (div_eq_iff hNe).mp he
    exact mul_left_cancel₀ w.im_pos.ne' (by simpa only [mul_one] using h.symm)
  change (B 1 0*w.re+B 1 1)^2 + (B 1 0*w.im)^2 = 1
  rw [mul_pow]
  exact hQ


/-- The physical horizontal coordinate is a continuous strictly monotone
parameter on each original terminal red arm, with either orientation. -/
theorem actual_finiteLeaf_terminal_ray_abscissa_monotone
    (hBC : ClassicalBCOldRootDelaunay) (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (i : LeafIndex t.val.1) :
    let R := F.realize t
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let P := finiteOriginUnitFrame t R
    let v := actualLeafVertex t.val i
    ∃ (a : Deck Γ) (b : R.cusps.lift.group) (Y : ℝ) (hY : 0 < Y),
      let B := inFrame P (b:SL(2,ℝ))
      let w (y : ℝ) := P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart v •
        (⟨⟨(1/2:ℝ),Y+Real.exp y⟩,add_pos hY (Real.exp_pos _)⟩:ℍ)))
      let ρ (y : ℝ) := (w y).re
      Continuous ρ ∧ (StrictMono ρ ∨ StrictAnti ρ) ∧ B 1 0 ≠ 0 ∧
        ∀ y, (w y).im = originRedHeight R.cusps.lift.group P (ρ y) ∧
          (B 1 0*ρ y+B 1 1)^2+(B 1 0*(w y).im)^2 = 1 := by
  intro R Γ P v
  obtain ⟨a,b,Y,hY,hB,hRay⟩ := actual_finiteLeaf_terminal_ray_single_deck_circle hBC F t hN i
  let input (y : ℝ) : ℍ := ⟨⟨(1/2:ℝ),Y+Real.exp y⟩,add_pos hY (Real.exp_pos _)⟩
  let transform (z : ℍ) := P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart v • z))
  let w := transform ∘ input
  let ρ (y : ℝ) := (w y).re
  have hInput : Continuous input := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (by
    change Continuous (fun y : ℝ => Complex.mk (1/2) (Y+Real.exp y))
    have he : (fun y : ℝ => Complex.mk (1/2) (Y+Real.exp y)) =
        (fun y : ℝ => ((1/2:ℝ):ℂ)+((Y+Real.exp y:ℝ):ℂ)*Complex.I) := by
      funext y
      apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
        sub_zero,mul_one,add_zero,zero_add]
    rw [he]
    fun_prop)
  have hTrans : Isometry transform :=
    (isometry_smul ℍ P⁻¹).comp ((isometry_smul ℍ (a:PSL2)).comp
      (isometry_smul ℍ (R.geometry.atlas.chart v)))
  have hCont : Continuous ρ := UpperHalfPlane.continuous_re.comp (hTrans.continuous.comp hInput)
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have hGraph (y : ℝ) : (w y).im = originRedHeight Δ P (ρ y) := by
    have hF : w y ∈ frontier (originHeightCell Δ P) :=
      (hRay (input y) rfl (le_add_of_nonneg_right (Real.exp_pos _).le)).1
    rw [frontier_originHeightCell_eq_red_graph Δ P p hp hForm] at hF
    exact hF
  have hInj : Function.Injective ρ := by
    intro y₁ y₂ hy
    have hIm : (w y₁).im = (w y₂).im := by rw [hGraph y₁,hy,hGraph y₂]
    have hW : w y₁ = w y₂ := UpperHalfPlane.ext (Complex.ext hy hIm)
    have hI := hTrans.injective hW
    have hYeq : Y+Real.exp y₁ = Y+Real.exp y₂ := congrArg UpperHalfPlane.im hI
    exact Real.exp_injective (add_left_cancel hYeq)
  refine ⟨a,b,Y,hY,hCont,hCont.strictMono_of_inj hInj,hB,fun y => ⟨hGraph y,?_⟩⟩
  exact (hRay (input y) rfl (le_add_of_nonneg_right (Real.exp_pos _).le)).2

/-- The original folded terminal red arm reaches a zero of the actual red
height. Its limiting abscissa is an endpoint of its one actual bisector. -/
theorem actual_finiteLeaf_terminal_red_arm_endpoint
    (hBC : ClassicalBCOldRootDelaunay) (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (i : LeafIndex t.val.1) :
    let R := F.realize t
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let P := finiteOriginUnitFrame t R
    let v := actualLeafVertex t.val i
    ∃ (a : Deck Γ) (b : R.cusps.lift.group) (Y : ℝ) (hY : 0 < Y) (x : ℝ),
      let B := inFrame P (b:SL(2,ℝ))
      let w (y : ℝ) := P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart v •
        (⟨⟨(1/2:ℝ),Y+Real.exp y⟩,add_pos hY (Real.exp_pos _)⟩:ℍ)))
      B 1 0 ≠ 0 ∧ Tendsto (fun y => (w y).re) atTop (𝓝 x) ∧
        Tendsto (fun y => (w y).im) atTop (𝓝 0) ∧
        originRedHeight R.cusps.lift.group P x = 0 ∧ (B 1 0*x+B 1 1)^2 = 1 := by
  intro R Γ P v
  obtain ⟨a,b,Y,hY,_,hMono,hB,hRay⟩ := actual_finiteLeaf_terminal_ray_abscissa_monotone hBC F t hN i
  let B := inFrame P (b:SL(2,ℝ))
  let input (y : ℝ) : ℍ := ⟨⟨(1/2:ℝ),Y+Real.exp y⟩,add_pos hY (Real.exp_pos _)⟩
  let transform (z : ℍ) := P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart v • z))
  let w := transform ∘ input
  let ρ (y : ℝ) := (w y).re
  have hCircle (s : ℝ) : (B 1 0*ρ s+B 1 1)^2+(B 1 0*(w s).im)^2 = 1 := (hRay s).2
  have hAbs (s : ℝ) : |ρ s| ≤ (1+|B 1 1|)/|B 1 0| := by
    apply (le_div_iff₀ (abs_pos.mpr hB)).mpr
    rw [←abs_mul,mul_comm (ρ s)]
    have hB' : |B 1 0*ρ s+B 1 1| ≤ 1 := by
      apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
      rw [sq_abs]
      nlinarith only [hCircle s,sq_nonneg (B 1 0*(w s).im)]
    calc
      |B 1 0*ρ s| = |(B 1 0*ρ s+B 1 1)-B 1 1| := by rw [add_sub_cancel_right]
      _ ≤ |B 1 0*ρ s+B 1 1|+|B 1 1| := abs_sub _ _
      _ ≤ _ := by gcongr
  have hLim : ∃ x : ℝ, Tendsto ρ atTop (𝓝 x) := by
    rcases hMono with hM | hM
    · refine ⟨(⨆ s,ρ s),tendsto_atTop_ciSup (show Monotone ρ from hM.monotone) ?_⟩
      refine ⟨(1+|B 1 1|)/|B 1 0|,?_⟩
      rintro _ ⟨s,rfl⟩
      exact (abs_le.mp (hAbs s)).2
    · refine ⟨(⨅ s,ρ s),tendsto_atTop_ciInf (show Antitone ρ from hM.antitone) ?_⟩
      refine ⟨-((1+|B 1 1|)/|B 1 0|),?_⟩
      rintro _ ⟨s,rfl⟩
      exact (abs_le.mp (hAbs s)).1
  obtain ⟨x,hX⟩ := hLim
  let Δ := R.cusps.lift.group
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨p,hp,hSign⟩ := finiteOriginUnitFrame_primitive t R
  let H := originRedHeight Δ P
  have hHeight : Tendsto (fun y => (w y).im) atTop (𝓝 (H x)) := by
    apply ((continuous_finiteOriginRedBoundaryHeight t R).continuousAt.tendsto.comp hX).congr
    exact fun s => (hRay s).1.symm
  have hZero : H x = 0 := by
    have hNneg : 0 ≤ H x := originRedHeight_nonnegative Δ P p hp hSign x
    by_contra h
    have hPos := lt_of_le_of_ne hNneg (Ne.symm h)
    let z₀ : ℍ := ⟨⟨x,H x⟩,hPos⟩
    have hW : Tendsto w atTop (𝓝 z₀) := by
      apply UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr
      have hRe := Complex.continuous_ofReal.continuousAt.tendsto.comp hX
      have hIm := Complex.continuous_ofReal.continuousAt.tendsto.comp hHeight
      have hId (z : ℂ) : (z.re:ℂ)+(z.im:ℂ)*Complex.I = z := by
        apply Complex.ext <;> simp
      change Tendsto (fun y => ((w y):ℂ)) atTop (𝓝 (z₀:ℂ))
      change Tendsto (fun y => (((w y).re:ℝ):ℂ)) atTop (𝓝 (x:ℂ)) at hRe
      change Tendsto (fun y => (((w y).im:ℝ):ℂ)) atTop (𝓝 (H x:ℂ)) at hIm
      have hT := hRe.add (hIm.mul (tendsto_const_nhds (x := Complex.I)))
      have hWId : (fun y : ℝ => ((w y).re:ℂ)+((w y).im:ℂ)*Complex.I) =
          (fun y : ℝ => (w y:ℂ)) := funext (fun y => hId (w y:ℂ))
      have hzId : (x:ℂ)+(H x:ℂ)*Complex.I = (z₀:ℂ) := hId (z₀:ℂ)
      rw [hWId,hzId] at hT
      exact hT
    have hNear : ∀ᶠ y in atTop, dist (w y) z₀ < 1 :=
      hW.eventually (ball_mem_nhds z₀ zero_lt_one)
    obtain ⟨y₀,hy₀⟩ := eventually_atTop.mp hNear
    let y := max y₀ (Real.log (Y+Real.exp 0)+dist z₀ (w 0)+2)
    have hyLarge : Real.log (Y+Real.exp 0)+dist z₀ (w 0)+2 ≤ y := le_max_right _ _
    have hD : dist (w y) z₀ < 1 := hy₀ y (le_max_left _ _)
    have hDist := dist_triangle (w y) z₀ (w 0)
    have hTrans : Isometry transform :=
      (isometry_smul ℍ P⁻¹).comp ((isometry_smul ℍ (a:PSL2)).comp
        (isometry_smul ℍ (R.geometry.atlas.chart v)))
    have hEq : dist (w y) (w 0) = dist (input y) (input 0) := hTrans.dist_eq _ _
    have hLog := UpperHalfPlane.dist_log_im_le (input y) (input 0)
    rw [Real.dist_eq,←hEq] at hLog
    have hGe : Real.log (Y+Real.exp y)-Real.log (Y+Real.exp 0) ≤ dist (w y) (w 0) :=
      (le_abs_self _).trans hLog
    have hLo : y ≤ Real.log (Y+Real.exp y) := by
      apply Real.exp_le_exp.mp
      rw [Real.exp_log (add_pos hY (Real.exp_pos _))]
      linarith only [hY]
    linarith only [hyLarge,hD,hDist,hGe,hLo]
  rw [hZero] at hHeight
  have hTerm := ((((hX.const_mul (B 1 0)).add_const (B 1 1)).pow 2).add
    ((hHeight.const_mul (B 1 0)).pow 2))
  have hConst : Tendsto (fun s => (B 1 0*ρ s+B 1 1)^2+(B 1 0*(w s).im)^2)
      atTop (𝓝 1) := tendsto_const_nhds.congr (fun y => (hCircle y).symm)
  have hEnd : (B 1 0*x+B 1 1)^2 = 1 := by
    simpa using tendsto_nhds_unique hTerm hConst
  exact ⟨a,b,Y,hY,x,hB,hX,hHeight,hZero,hEnd⟩

end WP.V5.Brownian.BC.CyclicReroot
