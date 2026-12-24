import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialStripCrossings
import Papers.WP.Proof.Geometry.KleinVerticalSideTails
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOrientedSideInvolution

/-! A whole compact period of the actual cuff has only finitely many
true side-crossing times, each coming from one transverse ideal side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.RetainedSides WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicCollar (diagonal_val)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

private theorem actual_origin_axial_chord_signs {x y r : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : klein (axis r) ∈ openSegment ℝ (finiteKleinIdeal x) (finiteKleinIdeal y)) :
    (x < 0 ∧ 0 < y) ∨ (y < 0 ∧ 0 < x) := by
  obtain ⟨a,b,ha,hb,_,he⟩ := h
  have hRe := congrArg Complex.re he
  simp only [Complex.smul_re,Complex.add_re] at hRe
  change a * (2*x/(1+x^2)) + b * (2*y/(1+y^2)) = 2 * (axis r).re / kleinDenom (axis r)
    at hRe
  rw [axis_re,mul_zero,zero_div] at hRe
  rcases lt_or_gt_of_ne hx with hx₀ | hx₀ <;> rcases lt_or_gt_of_ne hy with hy₀ | hy₀
  · have h₁ : a * (2*x/(1+x^2)) < 0 := mul_neg_of_pos_of_neg ha
      (div_neg_of_neg_of_pos (by linarith) (by positivity))
    have h₂ : b * (2*y/(1+y^2)) < 0 := mul_neg_of_pos_of_neg hb
      (div_neg_of_neg_of_pos (by linarith) (by positivity))
    linarith only [h₁,h₂,hRe]
  · exact Or.inl ⟨hx₀,hy₀⟩
  · exact Or.inr ⟨hy₀,hx₀⟩
  · have h₁ : 0 < a * (2*x/(1+x^2)) := by positivity
    have h₂ : 0 < b * (2*y/(1+y^2)) := by positivity
    linarith only [h₁,h₂,hRe]

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

/-- The actual side point of a true lifted directed side at a time
along the normalized true cuff. -/
def ActualOriginAxialSideCrosses (B : SL(2, ℝ)) (s : ActualOriginLiftedDirectedSide S i)
    (r : ℝ) : Prop :=
  let v := actualOriginLiftedFanVertex S i s.1
  klein (B • axis r) ∈ openSegment ℝ (v s.2) (v (s.2+1))

private theorem actual_origin_axial_side_has_finite_poles (B : SL(2, ℝ))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hFrame : let G := Matrix.SpecialLinearGroup.mapGL ℝ B
              let W := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
              W (kleinAction G Complex.I) = kleinAction G Complex.I ∧
                W (kleinAction G (finiteKleinIdeal 0)) = kleinAction G (finiteKleinIdeal 0))
    (t : ActualOriginLiftedFanCell S i) (k : Fin 3) :
    ∃ x : ℝ, x ≠ 0 ∧ kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal x) =
      actualOriginLiftedFanVertex S i t k := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  let u := actualOriginLiftedFanVertex S i t k
  let w := kleinAction G⁻¹ u
  have hu := (actual_origin_lifted_fan_vertex_geometry S i t).1 k
  have hw : ‖w‖ = 1 := (kleinAction_norm_one_iff _ hu.le).mpr hu
  have hMove : kleinAction G w = u :=
    kleinAction_inv_closedDisk G⁻¹ (by simpa only [mem_closedBall,dist_zero_right] using hu.le)
  have hNo := actual_origin_axial_deck_does_not_fix_fan_corner S i γ hγ t k
  have hNI : w ≠ Complex.I := by
    intro he
    have hFix := hFrame.1
    rw [←he,hMove] at hFix
    exact hNo hFix
  obtain ⟨x,hx⟩ := actual_origin_finite_ideal_coordinate_exists w hw hNI
  refine ⟨x,?_,?_⟩
  · intro he
    have hFix := hFrame.2
    rw [←he,hx,hMove] at hFix
    exact hNo hFix
  · rw [hx]
    exact hMove

private theorem actual_origin_normalize_crossing_side (B : SL(2, ℝ))
    (s : ActualOriginLiftedDirectedSide S i) (x y r : ℝ)
    (hx : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal x) =
      actualOriginLiftedFanVertex S i s.1 s.2)
    (hy : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (finiteKleinIdeal y) =
      actualOriginLiftedFanVertex S i s.1 (s.2 + 1))
    (hr : ActualOriginAxialSideCrosses S i B s r) :
    klein (axis r) ∈ openSegment ℝ (finiteKleinIdeal x) (finiteKleinIdeal y) := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  have hA : klein (B • axis r) ∈
      segment ℝ (actualOriginLiftedFanVertex S i s.1 s.2)
        (actualOriginLiftedFanVertex S i s.1 (s.2+1)) :=
    openSegment_subset_segment ℝ _ _ hr
  have hV : kleinAction G (klein (axis r)) = klein (B • axis r) := kleinAction_klein G _
  have hSeg := (kleinAction_mem_segment_iff G (finiteKleinIdeal x) (finiteKleinIdeal y)
    (klein (axis r)) (finiteKleinIdeal_norm x).le (finiteKleinIdeal_norm y).le
    (klein_norm_lt_one _).le).mp (by rwa [hx,hy,hV])
  have hNe (a : ℝ) : finiteKleinIdeal a ≠ klein (axis r) := by
    intro he
    have hNorm := finiteKleinIdeal_norm a
    rw [he] at hNorm
    exact (klein_norm_lt_one (axis r)).ne hNorm
  exact mem_openSegment_of_ne_left_right (hNe x) (hNe y) hSeg

/-- A literal original side crossed by the actual axial motion is
crossed at only one real parameter over a whole lift. -/
theorem actual_origin_axial_side_crossing_unique (B : SL(2, ℝ))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hFrame : let G := Matrix.SpecialLinearGroup.mapGL ℝ B
              let W := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
              W (kleinAction G Complex.I) = kleinAction G Complex.I ∧
                W (kleinAction G (finiteKleinIdeal 0)) = kleinAction G (finiteKleinIdeal 0))
    (s : ActualOriginLiftedDirectedSide S i) :
    {r | ActualOriginAxialSideCrosses S i B s r}.Subsingleton := by
  intro r hr u hu
  obtain ⟨x,hx,hX⟩ := actual_origin_axial_side_has_finite_poles S i B γ hγ hFrame s.1 s.2
  obtain ⟨y,hy,hY⟩ := actual_origin_axial_side_has_finite_poles S i B γ hγ hFrame s.1 (s.2+1)
  have hr' := actual_origin_normalize_crossing_side S i B s x y r hX hY hr
  have hu' := actual_origin_normalize_crossing_side S i B s x y u hX hY hu
  rcases actual_origin_axial_chord_signs hx hy hr' with ⟨hx₀,hy₀⟩ | ⟨hy₀,hx₀⟩
  · exact (actual_origin_axis_crossing_parameter_unique hx₀ hy₀ hr').trans
      (actual_origin_axis_crossing_parameter_unique hx₀ hy₀ hu').symm
  · rw [openSegment_symm] at hr' hu'
    exact (actual_origin_axis_crossing_parameter_unique hy₀ hx₀ hr').trans
      (actual_origin_axis_crossing_parameter_unique hy₀ hx₀ hu').symm

/-- One compact period of the true original cuff involves a finite set
of original physical side-crossing times. -/
theorem actual_origin_axial_side_crossing_times_finite (B : SL(2, ℝ))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hFrame : let G := Matrix.SpecialLinearGroup.mapGL ℝ B
              let W := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
              W (kleinAction G Complex.I) = kleinAction G Complex.I ∧
                W (kleinAction G (finiteKleinIdeal 0)) = kleinAction G (finiteKleinIdeal 0))
    (a b : ℝ) :
    {r ∈ Icc a b | ∃ s : ActualOriginLiftedDirectedSide S i,
      ActualOriginAxialSideCrosses S i B s r}.Finite := by
  let T := {t : ActualOriginLiftedFanCell S i | ∃ r ∈ Icc a b,
    klein (B • axis r) ∈ actualOriginLiftedFanTriangle S i t}
  let _ : Finite T := (actual_origin_axial_strip_meets_finite_triangles S i B a b).to_subtype
  let E (s : T × Fin 3) : Set ℝ := {r | ActualOriginAxialSideCrosses S i B (s.1.val,s.2) r}
  have hE (s : T × Fin 3) : (E s).Finite :=
    (actual_origin_axial_side_crossing_unique S i B γ hγ hFrame (s.1.val,s.2)).finite
  apply (finite_iUnion hE).subset
  rintro r ⟨hr,⟨⟨t,k⟩,hk⟩⟩
  let v := actualOriginLiftedFanVertex S i t
  have ht : klein (B • axis r) ∈ actualOriginLiftedFanTriangle S i t := by
    have hc := openSegment_subset_segment ℝ _ _ hk
    have hC : convexHull ℝ ({v k,v (k+1)} : Set ℂ) ⊆ actualOriginLiftedFanTriangle S i t := by
      apply convexHull_mono
      change ({v k,v (k+1)} : Set ℂ) ⊆ {v 0,v 1,v 2}
      fin_cases k <;> simp [Set.insert_subset_iff]
    apply hC
    rw [convexHull_pair]
    exact hc
  exact mem_iUnion.mpr ⟨(⟨t,r,hr,ht⟩,k),hk⟩

private theorem actual_origin_kleinAction_zero_of_upper_zero
    (A : SL(2, ℝ)) (hA : A 0 1 = 0) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (finiteKleinIdeal 0) = finiteKleinIdeal 0 := by
  let U : SL(2, ℝ) := ⟨!![0,-1;1,0],by norm_num [Matrix.det_fin_two]⟩
  have hU : originKleinPole U = finiteKleinIdeal 0 := by
    rw [originPole_eq_finiteKleinIdeal U (by norm_num [U])]
    norm_num [U]
  have hNZ : A 1 1 ≠ 0 := by
    have hDet := A.det_coe
    rw [Matrix.det_fin_two,hA,zero_mul,sub_zero] at hDet
    exact right_ne_zero_of_mul_eq_one hDet
  have h₀ : (U*A⁻¹) 1 0 = A 1 1 := by
    simp [U,Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply,Fin.sum_univ_two]
  have h₁ : (U*A⁻¹) 1 1 = 0 := by
    simp [U,Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply,Fin.sum_univ_two,hA]
  have he := originKleinPole_precompose A U
  rw [originPole_eq_finiteKleinIdeal _ (h₀.symm ▸ hNZ),h₁,zero_div,neg_zero,hU] at he
  exact he.symm

/-- The proved signed normal frame of the literal actual hyperbolic
cuff fixes both of its physical ideal endpoints. -/
theorem actual_origin_axial_conjugator_endpoints (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) :
    let B := conjugator A hA
    let G := Matrix.SpecialLinearGroup.mapGL ℝ B
    let W := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    W (kleinAction G Complex.I) = kleinAction G Complex.I ∧
      W (kleinAction G (finiteKleinIdeal 0)) = kleinAction G (finiteKleinIdeal 0) := by
  intro B G W
  let T := inFrame B A
  have hNormal : T = diagonal (traceLength A) ∨ T = -diagonal (traceLength A) := by
    rcases conjugator_spec A hA with h | h
    · left
      change B⁻¹*A*B = _
      calc
        _ = B⁻¹ * (B * diagonal (traceLength A) * B⁻¹) * B :=
          congrArg (fun M => B⁻¹ * M * B) h
        _ = _ := by group
    · right
      change B⁻¹*A*B = _
      calc
        _ = B⁻¹ * (-(B * diagonal (traceLength A) * B⁻¹)) * B :=
          congrArg (fun M => B⁻¹ * M * B) h
        _ = _ := by
          rw [mul_neg,neg_mul]
          congr 1
          group
  have hOff : T 0 1 = 0 ∧ T 1 0 = 0 := by
    rcases hNormal with h | h <;> rw [h] <;> norm_num [diagonal_val]
  have hI := (kleinAction_I_iff_lower_zero T).mpr hOff.2
  have hZ := actual_origin_kleinAction_zero_of_upper_zero T hOff.1
  have hTB : A*B = B*T := by dsimp only [T,inFrame]; group
  have move (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1) :
      W (kleinAction G x) = kleinAction G
        (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) x) := by
    dsimp only [G,W]
    rw [←slKleinAction_mul_closed A B hx,hTB,slKleinAction_mul_closed B T hx]
  exact ⟨(move _ (by simp)).trans (congrArg _ hI),
    (move _ (by simpa using (finiteKleinIdeal_norm 0).le)).trans (congrArg _ hZ)⟩

/-- Every actual compact hyperbolic cuff period has finitely many
transverse crossings in the literal original lifted quotient fan. -/
theorem actual_origin_hyperbolic_period_crossing_times_finite
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    let L := translationLength (γ : SL(2, ℝ))
    {r ∈ Icc a (a+L) | ∃ s : ActualOriginLiftedDirectedSide S i,
      ActualOriginAxialSideCrosses S i B s r}.Finite :=
  actual_origin_axial_side_crossing_times_finite S i _ γ hγ
    (actual_origin_axial_conjugator_endpoints (γ : SL(2, ℝ)) hγ) _ _

end WP.V5.Brownian.BC
