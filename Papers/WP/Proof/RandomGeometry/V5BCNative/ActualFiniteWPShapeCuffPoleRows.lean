import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeAxialPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialFiniteSideEvents
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNAxialCrossingOrder

/-! All three actual corners of every physical period contact become
finite nonzero, positively cyclically ordered poles in its cuff frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification (unipotent)
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC.FiniteForestGeometry

variable {s : Shape} {x : Coordinates s} (hx : StrictAdmissible 0 s x)
  [Fintype (Vertex (.inl ⟨s, x⟩))]
  (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (i : Fin (s.numLeaves + 2))

local notation "S" => R.val.cusps
local notation "Γ" => R.val.cusps.lift.group
local notation "K[" C "]" => kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ C)

/-- Every vertex of an original lifted tile has an actual unit labelled
cusp word; the true cuff avoids both zero and infinity in its axial frame. -/
theorem actual_finite_shape_cuff_corner_unit_rows
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (t : ActualOriginLiftedFanCell S i) (k : Fin 3) :
    ∃ (j : Fin (s.numLeaves + 2)) (d : FreeGroup (LeafIndex s)),
      let B := conjugator (γ : SL(2, ℝ)) hγ
      let M := actualFiniteShapeUnitCuspAxialRow R.val j d B
      originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val j d 1) =
        actualOriginLiftedFanVertex S i t k ∧
      M 1 0 ≠ 0 ∧ actualOriginCuspRowPosition M ≠ 0 ∧
      K[B] (finiteKleinIdeal (actualOriginCuspRowPosition M)) =
        actualOriginLiftedFanVertex S i t k := by
  obtain ⟨j,g,hg⟩ := actual_origin_lifted_shape_cusp_row_exists S i t k
  let d := (actualFiniteShapeWordEquiv x R.val).symm (R.val.cusps.lift.equivalence g)
  let B := conjugator (γ : SL(2, ℝ)) hγ
  let A := actualFiniteShapeUnitCuspAxialRow R.val j d 1
  let M := actualFiniteShapeUnitCuspAxialRow R.val j d B
  let P := actualOriginLiftedFanVertex S i t k
  have hWord : R.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv x R.val d) = g := by
    simp only [d,MulEquiv.apply_symm_apply,MulEquiv.symm_apply_apply]
  have hA : originKleinPole A = P := by
    rw [actual_origin_shape_cusp_row_pole] at hg
    simpa only [A,actualFiniteShapeUnitCuspAxialRow,hWord,mul_one,actualOriginLabelledCuspRow]
      using hg
  have hRow : M = A * B := by simp only [M,A,actualFiniteShapeUnitCuspAxialRow,mul_one]
  have hPole : K[B] (originKleinPole M) = P := by
    rw [hRow,←inv_inv B,originKleinPole_precompose,hA,map_inv,kleinAction_inv_closedDisk]
    rw [←hA]
    simpa only [mem_closedBall,dist_zero_right,originKleinPole_norm] using (le_refl (1:ℝ))
  have hEnds := actual_origin_axial_conjugator_endpoints (γ : SL(2, ℝ)) hγ
  change K[(γ : SL(2,ℝ))] (K[B] Complex.I) = K[B] Complex.I ∧
    K[(γ : SL(2,ℝ))] (K[B] (finiteKleinIdeal 0)) = K[B] (finiteKleinIdeal 0) at hEnds
  have hCannot := actual_origin_axial_deck_does_not_fix_fan_corner S i γ hγ t k
  have hFinite : M 1 0 ≠ 0 := by
    intro he
    rw [originPole_eq_I_of_lower_zero M he] at hPole
    have hFix := hEnds.1
    rw [hPole] at hFix
    exact hCannot hFix
  have hRead : originKleinPole M = finiteKleinIdeal (actualOriginCuspRowPosition M) :=
    originPole_eq_finiteKleinIdeal M hFinite
  rw [hRead] at hPole
  have hNonzero : actualOriginCuspRowPosition M ≠ 0 := by
    intro he
    rw [he] at hPole
    have hFix := hEnds.2
    rw [hPole] at hFix
    exact hCannot hFix
  exact ⟨j,d,hA,hFinite,hNonzero,hPole⟩

private theorem orient_swap_second_third (a b c : ℂ) : orient a c b = -orient a b c := by
  unfold orient cross
  simp only [Complex.sub_re,Complex.sub_im]
  ring

/-- The increasing finite order of a positively oriented physical triangle
is a cyclic rotation of the original side numbering. -/
theorem actual_origin_fn_exists_finite_axial_pole_rotation (X : Fin 3 → ℝ)
    (hX : Function.Injective X)
    (hOri : 0 < orient (finiteKleinIdeal (X 0)) (finiteKleinIdeal (X 1))
      (finiteKleinIdeal (X 2))) :
    ∃ k : Fin 3, X (0+k) < X (1+k) ∧ X (1+k) < X (2+k) := by
  have h01 : X 0 ≠ X 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hX h)
  have h12 : X 1 ≠ X 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hX h)
  have h20 : X 2 ≠ X 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (hX h)
  let a := finiteKleinIdeal (X 0)
  let b := finiteKleinIdeal (X 1)
  let c := finiteKleinIdeal (X 2)
  rcases lt_or_gt_of_ne h01 with h01 | h10
  · rcases lt_or_gt_of_ne h12 with h12 | h21
    · exact ⟨0,h01,h12⟩
    · rcases lt_or_gt_of_ne h20 with h20 | h02
      · exact ⟨2,h20,h01⟩
      · have h := actual_origin_finite_axial_triangle_orientation h02 h21
        change 0 < orient a c b at h
        rw [orient_swap_second_third] at h
        exact (not_lt_of_ge (neg_nonpos.mpr hOri.le) h).elim
  · rcases lt_or_gt_of_ne h20 with h20 | h02
    · rcases lt_or_gt_of_ne h12 with h12 | h21
      · exact ⟨1,h12,h20⟩
      · have h := actual_origin_finite_axial_triangle_orientation h21 h10
        change 0 < orient c b a at h
        rw [orient_cyclic c b a,orient_cyclic b a c,orient_swap_second_third] at h
        exact (not_lt_of_ge (neg_nonpos.mpr hOri.le) h).elim
    · have h := actual_origin_finite_axial_triangle_orientation h10 h02
      change 0 < orient b a c at h
      rw [orient_cyclic b a c,orient_swap_second_third] at h
      exact (not_lt_of_ge (neg_nonpos.mpr hOri.le) h).elim

private theorem actual_lifted_fan_hull (t : ActualOriginLiftedFanCell S i) :
    actualOriginLiftedFanTriangle S i t =
      convexHull ℝ (range (actualOriginLiftedFanVertex S i t)) := by
  unfold actualOriginLiftedFanTriangle actualOriginFramedFanTriangle
  apply congrArg (convexHull ℝ)
  ext z
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨k,rfl⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

set_option maxHeartbeats 950000 in
-- Pole, convex hull and actual frame expressions share the dependent finite model.
/-- Any original crossed tile has actual labelled cusp rows ordered by the
unique increasing finite cyclic rotation. Its extreme poles straddle the
physical cuff and the middle pole is nonzero. -/
theorem actual_finite_shape_cuff_tile_oriented_poles
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (t : ActualOriginLiftedFanCell S i)
    (hAxis : ∃ r, klein ((conjugator (γ : SL(2, ℝ)) hγ) • axis r) ∈
      actualOriginLiftedFanTriangle S i t) :
    ∃ (rotation : Fin 3) (j : Fin 3 → Fin (s.numLeaves + 2))
      (d : Fin 3 → FreeGroup (LeafIndex s)),
      let B := conjugator (γ : SL(2, ℝ)) hγ
      let M (k : Fin 3) := actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) B
      let X (k : Fin 3) := actualOriginCuspRowPosition (M k)
      (∀ k, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) 1) =
        actualOriginLiftedFanVertex S i t (k + rotation)) ∧
      (∀ k, M k 1 0 ≠ 0) ∧ (∀ k, X k ≠ 0) ∧ X 0 < X 1 ∧ X 1 < X 2 ∧
      X 0 < 0 ∧ 0 < X 2 ∧
      (∀ k, K[B] (finiteKleinIdeal (X k)) = actualOriginLiftedFanVertex S i t (k + rotation)) := by
  let B := conjugator (γ : SL(2, ℝ)) hγ
  choose j d hj using (fun k => actual_finite_shape_cuff_corner_unit_rows hx R i γ hγ t k)
  let X (k : Fin 3) := actualOriginCuspRowPosition
    (actualFiniteShapeUnitCuspAxialRow R.val (j k) (d k) B)
  let A (k : Fin 3) := finiteKleinIdeal (X k)
  let V := actualOriginLiftedFanVertex S i t
  have hMove (k : Fin 3) : K[B] (A k) = V k := (hj k).2.2.2
  have hOri : 0 < orient (A 0) (A 1) (A 2) := by
    have he := (kleinAction_orient_sign_closed (Matrix.SpecialLinearGroup.mapGL ℝ B)
      (A 0) (A 1) (A 2) (finiteKleinIdeal_norm _).le (finiteKleinIdeal_norm _).le
      (finiteKleinIdeal_norm _).le).1
    rw [show (Matrix.SpecialLinearGroup.mapGL ℝ B).val.det = 1 from B.det_coe,
      one_pow,one_mul,hMove 0,hMove 1,hMove 2] at he
    exact he.mp (actual_origin_lifted_fan_vertex_geometry S i t).2
  have hX (k l : Fin 3) (h : X k = X l) : k = l := by
    have he : A k = A l := congrArg finiteKleinIdeal h
    have h01 (he : A 0 = A 1) : False := by rw [←he,show orient (A 0) (A 0) (A 2) = 0 by
      simp only [orient,sub_self,cross_zero_left]] at hOri; exact (lt_irrefl _ hOri)
    have h02 (he : A 0 = A 2) : False := by
      rw [←he,orient_self_left] at hOri
      exact lt_irrefl _ hOri
    have h12 (he : A 1 = A 2) : False := by
      rw [←he,orient_self_right] at hOri
      exact lt_irrefl _ hOri
    fin_cases k <;> fin_cases l
    · rfl
    · exact (h01 he).elim
    · exact (h02 he).elim
    · exact (h01 he.symm).elim
    · rfl
    · exact (h12 he).elim
    · exact (h02 he.symm).elim
    · exact (h12 he.symm).elim
    · rfl
  obtain ⟨rotation,hSort₀,hSort₁⟩ := actual_origin_fn_exists_finite_axial_pole_rotation X
    (fun _ _ h => hX _ _ h) hOri
  have hRotate : range A = range (fun k : Fin 3 => A (k + rotation)) := by
    ext u
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨k - rotation,congrArg A (sub_add_cancel k rotation)⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k + rotation,rfl⟩
  have hD : range A ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨k,rfl⟩
    simp only [mem_closedBall,dist_zero_right,A,finiteKleinIdeal_norm,le_refl]
  have hImg : K[B] '' convexHull ℝ (range A) = actualOriginLiftedFanTriangle S i t := by
    rw [kleinAction_image_convexHull_closed_exact _ _ hD,actual_lifted_fan_hull hx R i,
      ←range_comp]
    exact congrArg (convexHull ℝ) (congrArg range (funext hMove))
  obtain ⟨r,hR⟩ := hAxis
  obtain ⟨z,hz,hEq⟩ := hImg.symm ▸ hR
  have hK : K[B] (klein (axis r)) = klein (B • axis r) := kleinAction_klein _ _
  have hFind : z = klein (axis r) := kleinAction_injOn_closedDisk _
    (convexHull_min hD (convex_closedBall _ _) hz)
    (by simpa only [mem_closedBall,dist_zero_right] using (klein_norm_lt_one _).le)
    (hEq.trans hK.symm)
  rw [hFind,hRotate] at hz
  have hNZ (k : Fin 3) : X k ≠ 0 := (hj k).2.2.1
  have hRe : (klein (axis r)).re = 0 := by
    change 2 * (axis r).re / kleinDenom (axis r) = 0
    rw [axis_re,mul_zero,zero_div]
  have hLeft : X (0 + rotation) < 0 := by
    by_contra! he
    have hAll : ∀ k : Fin 3, 0 < X (k + rotation) := by
      have hP := lt_of_le_of_ne he (hNZ _).symm
      intro k
      fin_cases k
      · exact hP
      · exact hP.trans hSort₀
      · exact hP.trans (hSort₀.trans hSort₁)
    have hSubset : range (fun k : Fin 3 => A (k + rotation)) ⊆ {u : ℂ | 0 < u.re} := by
      rintro _ ⟨k,rfl⟩
      change 0 < 2 * X (k + rotation) / (1 + X (k + rotation)^2)
      have h := hAll k
      positivity
    have he' := convexHull_min hSubset (convex_halfSpace_gt Complex.reCLM.isLinear 0) hz
    change 0 < (klein (axis r)).re at he'
    exact (ne_of_gt he') hRe
  have hRight : 0 < X (2 + rotation) := by
    by_contra! he
    have hAll : ∀ k : Fin 3, X (k + rotation) < 0 := by
      have hN := lt_of_le_of_ne he (hNZ _)
      intro k
      fin_cases k
      · exact (hSort₀.trans hSort₁).trans hN
      · exact hSort₁.trans hN
      · exact hN
    have hSubset : range (fun k : Fin 3 => A (k + rotation)) ⊆ {u : ℂ | u.re < 0} := by
      rintro _ ⟨k,rfl⟩
      change 2 * X (k + rotation) / (1 + X (k + rotation)^2) < 0
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (hAll k)) (by positivity)
    have he' := convexHull_min hSubset (convex_halfSpace_lt Complex.reCLM.isLinear 0) hz
    change (klein (axis r)).re < 0 at he'
    exact he'.ne hRe
  exact ⟨rotation,fun k => j (k+rotation),fun k => d (k+rotation),
    fun k => (hj _).1,fun k => (hj _).2.1,fun k => hNZ _,hSort₀,hSort₁,hLeft,hRight,
    fun k => hMove _⟩

/-- A finite physical cusp pole has a nonvanishing lower-left entry in
its literal signed SL peripheral word in that exact axial frame. -/
theorem actual_finite_shape_axial_cusp_word_lower_left_ne_zero
    (j : Fin (s.numLeaves + 2)) (d : FreeGroup (LeafIndex s)) (V : SL(2, ℝ)) :
    let M := actualFiniteShapeUnitCuspAxialRow R.val j d V
    let w := d * actualFiniteShapePeripheralWord R.val j * d⁻¹
    let B := V⁻¹ * actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s x) w * V
    M 1 0 ≠ 0 → B 1 0 ≠ 0 := by
  intro M w B hM he
  have hNorm : project M * project B * (project M)⁻¹ = project (unipotent 1) :=
    actual_finite_shape_unit_cusp_axial_row_normalizes hx hx R R j d V
  let C := M⁻¹ * unipotent 1 * M
  have hp : project C = project B := by
    simp only [C,map_mul,map_inv]
    rw [←hNorm]
    group
  have hC : C 1 0 = -(M 1 0)^2 := by
    simp [C,Matrix.SpecialLinearGroup.SL2_inv_expl,unipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hBad : C 1 0 = 0 := by
    rcases sl2_eq_or_eq_neg_of_projective_eq C B hp with h | h
    · exact (congrArg (fun D : SL(2, ℝ) => D 1 0) h).symm.trans he
    · have hC' : B 1 0 = -C 1 0 := congrArg (fun D : SL(2, ℝ) => D 1 0) h
      apply neg_eq_zero.mp
      exact hC'.symm.trans he
  exact (neg_ne_zero.mpr (pow_ne_zero 2 hM)) (hC.symm.trans hBad)

end WP.V5.Brownian.BC.FiniteForestGeometry
