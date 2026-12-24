import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedBoundary
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

/-! Interior and frontier of the original nearest-origin height cell. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ))

theorem isClosed_originHeightCell (P : SL(2, ℝ)) :
    IsClosed (originHeightCell Γ P) := by
  have hCell : originHeightCell Γ P =
      ⋂ a : Γ, {z : ℍ | (inFrame P (a : SL(2, ℝ)) • z).im ≤ z.im} := by
    ext z
    simp only [originHeightCell, mem_ofPred_eq, mem_iInter]
  rw [hCell]
  exact isClosed_iInter fun a =>
    isClosed_le (UpperHalfPlane.continuous_im.comp (isometry_smul ℍ (inFrame P a)).continuous)
      UpperHalfPlane.continuous_im

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The interior of the actual height cell is the strict epigraph of the
red graph, even when the positive red height has no uniform lower bound. -/
theorem interior_originHeightCell_eq_strict_epigraph (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) :
    interior (originHeightCell Γ P) = {z : ℍ | originRedHeight Γ P z.re < z.im} := by
  classical
  ext z
  constructor
  · intro hz
    have hCell := (originHeightCell_mem_iff_redHeight Γ P p hp hForm z).mp
      (interior_subset hz)
    apply lt_of_le_of_ne hCell
    intro hEqual
    obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
    let w : ℍ := ⟨⟨z.re,z.im * Real.exp (-ε/2)⟩,
      mul_pos z.im_pos (Real.exp_pos _)⟩
    have hx : w.re = z.re := rfl
    have hy : w.im < z.im := by
      change z.im * Real.exp (-ε/2) < z.im
      simpa only [mul_one] using mul_lt_mul_of_pos_left
        (Real.exp_lt_one_iff.mpr (by linarith only [hε] : -ε/2 < 0)) z.im_pos
    have hDist : dist w z = ε/2 := by
      rw [UpperHalfPlane.dist_of_re_eq hx, Real.dist_eq]
      change |Real.log (z.im * Real.exp (-ε/2)) - Real.log z.im| = ε/2
      rw [Real.log_mul z.im_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
        abs_of_nonpos (by linarith only [hε])]
      ring
    have hw := (originHeightCell_mem_iff_redHeight Γ P p hp hForm w).mp
      (interior_subset (hBall ((mem_ball).mpr (hDist ▸ half_lt_self hε))))
    rw [hx,hEqual] at hw
    exact hy.not_ge hw
  · intro hz
    let h := z.im/2
    obtain ⟨F,hF⟩ := actual_origin_redHeight_attained_on_finite_circles Γ P p hp hForm
      (z.re - 1) (z.re + 1) h (half_pos z.im_pos)
    let O₁ : Set ℍ := {w | w.re ∈ Ioo (z.re - 1) (z.re + 1)}
    let O₂ : Set ℍ := {w | h < w.im}
    let O₃ : Set ℍ := ⋂ a ∈ F, {w : ℍ | originCircleHeight (inFrame P a) w.re < w.im}
    have hO₁ : IsOpen O₁ := isOpen_Ioo.preimage UpperHalfPlane.continuous_re
    have hO₂ : IsOpen O₂ := isOpen_lt continuous_const UpperHalfPlane.continuous_im
    have hO₃ : IsOpen O₃ := by
      apply isOpen_biInter_finset
      intro a _
      refine isOpen_lt ?_ UpperHalfPlane.continuous_im
      have hre : Continuous (fun w : ℍ => w.re) := UpperHalfPlane.continuous_re
      unfold originCircleHeight
      fun_prop
    have hOn : z ∈ (O₁ ∩ O₂) ∩ O₃ := by
      refine ⟨⟨⟨by linarith,by linarith⟩,half_lt_self z.im_pos⟩,?_⟩
      simp only [O₃,mem_iInter,mem_ofPred_eq]
      exact fun a _ => (originCircleHeight_le_originRedHeight Γ P p hp hForm a z.re).trans_lt hz
    apply interior_maximal ?_ ((hO₁.inter hO₂).inter hO₃) hOn
    intro w hw
    rcases hw with ⟨⟨hx,hy⟩,hFin⟩
    refine (originHeightCell_mem_iff_redHeight Γ P p hp hForm w).mpr ?_
    by_contra! hBad
    have hAbove : h < originRedHeight Γ P w.re := lt_trans hy hBad
    obtain ⟨a,ha,_,he,_⟩ := hF w.re ⟨hx.1.le,hx.2.le⟩ hAbove
    simp only [O₃,mem_iInter,mem_ofPred_eq] at hFin
    exact hBad.not_gt (he ▸ hFin a ha)

/-- In the actual upper half plane, the frontier of the closed height cell
is the positive-height graph of the red bottom. -/
theorem frontier_originHeightCell_eq_red_graph (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) :
    frontier (originHeightCell Γ P) = {z : ℍ | z.im = originRedHeight Γ P z.re} := by
  rw [frontier,(isClosed_originHeightCell Γ P).closure_eq,
    interior_originHeightCell_eq_strict_epigraph Γ P p hp hForm]
  ext z
  simp only [mem_sdiff,mem_ofPred_eq,originHeightCell_mem_iff_redHeight Γ P p hp hForm,not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

open Common WP.V5.Brownian.BC.Geometry in
/-- The real red frontier on the original strict finite quotient, in its
own width-one frame, consists exactly of maximal-height points with an
equal-height competing deck element outside the parabolic stabilizer. -/
theorem finiteOrigin_actual_red_frontier_iff_deck_tie
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (z : ℍ) :
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    z ∈ frontier (originHeightCell Γ P) ↔
      z ∈ originHeightCell Γ P ∧
        ∃ a : Γ, let M := inFrame P (a : SL(2, ℝ))
          M 1 0 ≠ 0 ∧ (M • z).im = z.im := by
  intro Γ P
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  rw [frontier_originHeightCell_eq_red_graph Γ P p hp hForm]
  change z.im = originRedHeight Γ P z.re ↔ _
  constructor
  · intro he
    have hz := (originHeightCell_mem_iff_redHeight Γ P p hp hForm z).mpr he.ge
    exact ⟨hz,(originRedHeight_eq_height_iff_nonstabilizing_tie Γ P p hp hForm hz).mp he⟩
  · rintro ⟨hz,he⟩
    exact (originRedHeight_eq_height_iff_nonstabilizing_tie Γ P p hp hForm hz).mpr he

omit [IsCancelSMul Γ ℍ] in
/-- A maximal origin-height representative cannot reach arbitrarily low
height while its original quotient point stays in a bounded ball. -/
theorem originHeightCell_log_le_quotient_dist (P : SL(2,ℝ)) {z : ℍ}
    (hz : z ∈ originHeightCell Γ P) (w : ℍ) :
    Real.log w.im-Real.log z.im ≤
      dist (OrbitSurface.projection Γ (P • w)) (OrbitSurface.projection Γ (P • z)) := by
  obtain ⟨a,ha⟩ := OrbitSurface.exists_dist_projection_eq Γ (P • w) (P • z)
  let u := inFrame P (a:SL(2,ℝ)) • z
  have hu : u.im ≤ z.im := hz a
  have hAct : P • u = a • (P • z) := by
    change P • ((P⁻¹*(a:SL(2,ℝ))*P) • z) = (a:SL(2,ℝ)) • (P • z)
    rw [mul_smul,mul_smul,smul_inv_smul]
  have hDist : dist w u = dist (OrbitSurface.projection Γ (P • w))
      (OrbitSurface.projection Γ (P • z)) := by
    rw [←(isometry_smul ℍ P).dist_eq,hAct,←ha]
  have hLog := UpperHalfPlane.dist_log_im_le w u
  rw [Real.dist_eq,hDist] at hLog
  linarith only [(le_abs_self _).trans hLog,Real.log_le_log u.im_pos hu]

open Common WP.V5.Brownian.BC.Geometry in
/-- On every compact part of the actual finite quotient, a finite family
of physical deck circles covers the whole red bottom in one period. -/
theorem finiteOrigin_actual_compact_part_red_circles
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    let Γ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    letI := R.cusps.discrete
    letI := R.cusps.free
    ∀ K : Set (OrbitSurface Γ), IsCompact K →
      ∃ h : ℝ, 0 < h ∧ ∃ A : Finset Γ,
        ∀ z : ℍ, z.re ∈ Icc 0 1 → z ∈ frontier (originHeightCell Γ P) →
          OrbitSurface.projection Γ (P • z) ∈ K →
          h < z.im ∧ ∃ a ∈ A, let M := inFrame P (a:SL(2,ℝ))
            M 1 0 ≠ 0 ∧ originCircleHeight M z.re = z.im ∧
              (M 1 0*z.re+M 1 1)^2+(M 1 0*z.im)^2 = 1 := by
  intro Γ P K hK
  let : DiscreteTopology Γ := R.cusps.discrete
  let : IsCancelSMul Γ ℍ := R.cusps.free
  let o := OrbitSurface.projection Γ (P • UpperHalfPlane.I)
  obtain ⟨r,_,hBound⟩ := hK.isBounded.subset_closedBall_lt (0:ℝ) o
  let h := Real.exp (-r)/2
  have hh : 0 < h := half_pos (Real.exp_pos _)
  obtain ⟨A,hA⟩ := finiteOrigin_actual_redHeight_attained_on_finite_circles t R 0 1 h hh
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  refine ⟨h,hh,A,fun z hx hz hzK => ?_⟩
  have he : z.im = originRedHeight Γ P z.re := by
    rw [frontier_originHeightCell_eq_red_graph Γ P p hp hForm] at hz
    exact hz
  have hCell : z ∈ originHeightCell Γ P := (isClosed_originHeightCell Γ P).frontier_subset hz
  have hR := hBound hzK
  rw [mem_closedBall,dist_comm] at hR
  have hLog := (originHeightCell_log_le_quotient_dist Γ P hCell UpperHalfPlane.I).trans hR
  change Real.log (1:ℝ)-Real.log z.im ≤ r at hLog
  rw [Real.log_one,zero_sub] at hLog
  have hExp : Real.exp (-r) ≤ z.im := by
    rw [←Real.exp_log z.im_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hLog])
  have hHz : h < z.im := (half_lt_self (Real.exp_pos (-r))).trans_le hExp
  obtain ⟨a,ha,hc,hArc,hCircle⟩ := hA z.re hx (he ▸ hHz)
  exact ⟨hHz,a,ha,hc,hArc.trans he.symm,by rwa [he]⟩

/-- A zero of the true red height gives a vertical ray eventually contained
in one cusp of the same original quotient. Compact escape is controlled by
the logarithmic height inequality, and the open cusp regions are disjoint. -/
theorem originRedHeight_zero_ray_enters_single_cusp (P : SL(2,ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (x : ℝ) (hx : originRedHeight Γ P x = 0) :
    ∃ c : ParabolicCuspClass Γ, ∃ h : ℝ, 0 < h ∧
      ∀ y : ℝ, ∀ hy : 0 < y, y < h →
        OrbitSurface.projection Γ (P • (⟨⟨x,y⟩,hy⟩:ℍ)) ∈ cuspClassRegionAt Γ (1/4) c := by
  classical
  let K := deepParabolicTruncation Γ (1/4)
  have hK : IsCompact K := isCompact_deepParabolicTruncation Γ hArea _ (by norm_num)
  let o := OrbitSurface.projection Γ (P • UpperHalfPlane.I)
  obtain ⟨r,_,hBound⟩ := hK.isBounded.subset_closedBall_lt (0:ℝ) o
  let h := Real.exp (-r)
  let S := Ioo (0:ℝ) h
  have hh : 0 < h := Real.exp_pos _
  let V (y : S) : ℍ := ⟨⟨x,(y:ℝ)⟩,y.property.1⟩
  let q (y : S) := OrbitSurface.projection Γ (P • V y)
  have hV : Continuous V := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (by
    change Continuous (fun y : S => Complex.mk x (y:ℝ))
    have he : (fun y : S => Complex.mk x (y:ℝ)) =
        (fun y : S => (x:ℂ)+((y:ℝ):ℂ)*Complex.I) := by
      funext y
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [he]
    fun_prop)
  have hQ : Continuous q := (OrbitSurface.continuous_projection Γ).comp
    ((isometry_smul ℍ P).continuous.comp hV)
  let W := range q
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo _ _).isPreconnected
  have hW : IsPreconnected W := isPreconnected_range hQ
  have hOutside (y : S) : q y ∈ ⋃ c : ParabolicCuspClass Γ, cuspClassRegionAt Γ (1/4) c := by
    rw [←parabolicThinPart_eq_cuspClassRegions]
    by_contra hn
    have hy : q y ∈ K := hn
    have hR := hBound hy
    rw [mem_closedBall,dist_comm] at hR
    have hCell : V y ∈ originHeightCell Γ P := by
      apply (originHeightCell_mem_iff_redHeight Γ P p hp hForm _).mpr
      change originRedHeight Γ P x ≤ (y:ℝ)
      rw [hx]
      exact y.property.1.le
    have hLog := (originHeightCell_log_le_quotient_dist Γ P hCell UpperHalfPlane.I).trans hR
    change Real.log 1-Real.log (y:ℝ) ≤ r at hLog
    rw [Real.log_one,zero_sub] at hLog
    have hY := Real.log_lt_log y.property.1 y.property.2
    change Real.log (y:ℝ) < Real.log (Real.exp (-r)) at hY
    rw [Real.log_exp] at hY
    linarith only [hLog,hY]
  let y₀ : S := ⟨h/2,half_pos hh,half_lt_self hh⟩
  obtain ⟨c,hC⟩ := mem_iUnion.mp (hOutside y₀)
  let U := cuspClassRegionAt Γ (1/4) c
  let O := ⋃ d : {d : ParabolicCuspClass Γ // d ≠ c}, cuspClassRegionAt Γ (1/4) d.val
  have hU : IsOpen U := isOpen_cuspClassRegionAt Γ _ _
  have hO : IsOpen O := isOpen_iUnion (fun d => isOpen_cuspClassRegionAt Γ _ d.val)
  have hDisj : Disjoint U O := by
    apply Set.disjoint_left.mpr
    intro z hzU hzO
    obtain ⟨d,hd⟩ := mem_iUnion.mp hzO
    exact (Set.disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ d.property.symm)) hzU hd
  have hCover : W ⊆ U ∪ O := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨d,hd⟩ := mem_iUnion.mp (hOutside y)
    by_cases he : d = c
    · subst d
      exact Or.inl hd
    · exact Or.inr (mem_iUnion.mpr ⟨⟨d,he⟩,hd⟩)
  have hHit : (W ∩ U).Nonempty := ⟨q y₀,mem_range_self y₀,hC⟩
  have hStay := hW.subset_left_of_subset_union hU hO hDisj hCover hHit
  exact ⟨c,h,hh,fun y hy hyh => hStay (mem_range_self (⟨y,hy,hyh⟩:S))⟩

end WP.V5.Brownian.BC
