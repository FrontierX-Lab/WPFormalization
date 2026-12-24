import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTriangle

/-! The two true common ideal corners and the opposite third corners of an original seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry SideDevelopment
open WP.V5.Local WP.V5.Local.Representation

/-- The ideal-point action depends only on the actual projective frame. -/
theorem slKleinAction_eq_of_mk_eq_closed (P Q : SL(2,ℝ))
    (h : (QuotientGroup.mk P:PSL2) = QuotientGroup.mk Q) {q : ℂ}
    (hq : q ∈ closedBall (0:ℂ) 1) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) q =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) q := by
  let p := Matrix.SpecialLinearGroup.mapGL ℝ P
  let r := Matrix.SpecialLinearGroup.mapGL ℝ Q
  have he : EqOn (kleinAction p) (kleinAction r) (ball (0:ℂ) 1) := by
    intro w hw
    have hlt : ‖w‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hw
    rw [←klein_inverseKlein w hlt,kleinAction_klein,kleinAction_klein]
    let z : ℍ := ⟨inverseKlein w,inverseKlein_im_pos w hlt⟩
    change klein (P • z) = klein (Q • z)
    rw [←mk_smul,←mk_smul,h]
  apply he.of_subset_closure (continuousOn_kleinAction_closedDisk p)
    (continuousOn_kleinAction_closedDisk r) ball_subset_closedBall ?_ hq
  rw [closure_ball 0 (by norm_num : (1:ℝ) ≠ 0)]

private theorem sideFrameSL_klein_corner (j i : Fin 3) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (sideFrameSL j)) (triangleKleinCorner i) =
      triangleKleinCorner (j+(i+1)) := by
  have hg (S : SL(2,ℝ)) (i k : Fin 2) :
      Matrix.SpecialLinearGroup.mapGL ℝ S i k = S i k := rfl
  apply Complex.ext <;>
    fin_cases j <;> fin_cases i <;>
    norm_num [sideFrameSL,triangleKleinCorner,kleinAction,fractionalAffine,
      kleinActionNumer,kleinActionDenom,hg,Fin.add_def]

private theorem reversalSL_klein_corners (c : ℝ) :
    let G := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (reversalSL c))
    G (-Complex.I) = Complex.I ∧ G Complex.I = -Complex.I ∧ (G 1).re < 0 := by
  intro G
  let A := Real.exp (-c/2)
  let B := Real.exp (c/2)
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (reversalSL c)
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have h00 : g 0 0 = 0 := rfl
  have h01 : g 0 1 = -A := rfl
  have h10 : g 1 0 = B := rfl
  have h11 : g 1 1 = 0 := rfl
  have hD₀ : kleinActionDenom g (-Complex.I) = 2*A^2 := by
    simp only [kleinActionDenom,h00,h01,h10,h11,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im]
    ring
  have hD₂ : kleinActionDenom g Complex.I = 2*B^2 := by
    simp only [kleinActionDenom,h00,h01,h10,h11,Complex.I_re,Complex.I_im]
    ring
  have hN₀ : kleinActionNumer g (-Complex.I) = ⟨0,2*A^2⟩ := by
    apply Complex.ext <;>
      simp only [kleinActionNumer,h00,h01,h10,h11,Complex.neg_re,Complex.neg_im,
        Complex.I_re,Complex.I_im] <;> ring
  have hN₂ : kleinActionNumer g Complex.I = ⟨0,-2*B^2⟩ := by
    apply Complex.ext <;>
      simp only [kleinActionNumer,h00,h01,h10,h11,Complex.I_re,Complex.I_im] <;> ring
  have hN₁ : (kleinActionNumer g 1).re = -(2*A*B) := by
    simp only [kleinActionNumer,h00,h01,h10,h11,Complex.one_re,Complex.one_im]
    ring
  refine ⟨?_,?_,?_⟩
  · change kleinAction g (-Complex.I) = Complex.I
    rw [kleinAction,fractionalAffine,hD₀,hN₀]
    apply Complex.ext
    · simp only [Complex.smul_re,smul_eq_mul,Complex.I_re,mul_zero]
    · simp only [Complex.smul_im,smul_eq_mul,Complex.I_im]
      exact inv_mul_cancel₀ (by positivity)
  · change kleinAction g Complex.I = -Complex.I
    rw [kleinAction,fractionalAffine,hD₂,hN₂]
    apply Complex.ext
    · simp only [Complex.smul_re,smul_eq_mul,Complex.neg_re,Complex.I_re,mul_zero,neg_zero]
    · simp only [Complex.smul_im,smul_eq_mul,Complex.neg_im,Complex.I_im]
      rw [show -2*B^2 = -(2*B^2) by ring,mul_neg,inv_mul_cancel₀ (by positivity)]
  · change (kleinAction g 1).re < 0
    simp only [kleinAction,fractionalAffine,Complex.smul_re,smul_eq_mul,hN₁]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (kleinActionDenom_pos_closed g 1 (by simp)))
      (neg_lt_zero.mpr (by positivity))

private theorem reversal_inv_eq (c : ℝ) : (reversal c)⁻¹ = reversal c := by
  apply psl_eq_of_agree_two _ _ (sidePoint 2 0) (sidePoint 2 1)
    (fun h => zero_ne_one (sidePoint_injective 2 h))
  all_goals
    apply MulAction.injective (reversal c)
    change reversal c • ((reversal c)⁻¹ • sidePoint 2 _) =
      reversal c • (reversal c • sidePoint 2 _)
    rw [smul_inv_smul,reversal_smul,reversal_smul,sub_sub_cancel]

/-- The projective ordinary-seam relation determines both reversed
common ideal corners and the signs of the two opposite corners. -/
theorem klein_seam_corners_of_transition (S T : SL(2,ℝ)) (j k : Fin 3) (r : ℝ)
    (hTransition : (QuotientGroup.mk (T*sideFrameSL k):PSL2) =
      QuotientGroup.mk (S*sideFrameSL j*reversalSL r)) :
    let G (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (triangleKleinCorner i)
    let H (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (triangleKleinCorner i)
    G j = H (k+1) ∧ G (j+1) = H k ∧
    0 < orient (G j) (G (j+1)) (G (j+2)) ∧
    orient (G j) (G (j+1)) (H (k+2)) < 0 := by
  intro G H
  let A := S*sideFrameSL j
  let B := T*sideFrameSL k
  let a := Matrix.SpecialLinearGroup.mapGL ℝ A
  let b := Matrix.SpecialLinearGroup.mapGL ℝ B
  let J := reversalSL r
  let g := Matrix.SpecialLinearGroup.mapGL ℝ J
  have hAB : (QuotientGroup.mk B:PSL2) = QuotientGroup.mk (A*J) := hTransition
  have hq (i : Fin 3) : triangleKleinCorner i ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm i).le
  have hC (i : Fin 3) : kleinAction a (triangleKleinCorner i) = G (j+(i+1)) := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S*sideFrameSL j)) _ = _
    rw [slKleinAction_mul_closed _ _ (hq i), sideFrameSL_klein_corner]
  have hD (i : Fin 3) : kleinAction b (triangleKleinCorner i) = H (k+(i+1)) := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (T*sideFrameSL k)) _ = _
    rw [slKleinAction_mul_closed _ _ (hq i), sideFrameSL_klein_corner]
  have hR (i : Fin 3) : kleinAction b (triangleKleinCorner i) =
      kleinAction a (kleinAction g (triangleKleinCorner i)) := by
    rw [show kleinAction b (triangleKleinCorner i) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (A*J)) (triangleKleinCorner i)
      from slKleinAction_eq_of_mk_eq_closed _ _ hAB (hq i),slKleinAction_mul_closed _ _ (hq i)]
  have hr₀ : kleinAction g (triangleKleinCorner 0) = triangleKleinCorner 2 :=
    (reversalSL_klein_corners r).1
  have hr₂ : kleinAction g (triangleKleinCorner 2) = triangleKleinCorner 0 :=
    (reversalSL_klein_corners r).2.1
  have hr₁ : (kleinAction g (triangleKleinCorner 1)).re < 0 :=
    (reversalSL_klein_corners r).2.2
  have e0 := hC 2
  have e1 := hC 0
  have e2 := hC 1
  have f0 := hD 2
  have f1 := hD 0
  have f2 := hD 1
  norm_num at e0 e1 e2 f0 f1 f2
  have hSame₀ := hR 0
  have hSame₂ := hR 2
  rw [hr₀,f1,e0] at hSame₀
  rw [hr₂,f0,e1] at hSame₂
  have hN (i : Fin 3) := (triangleKleinCorner_norm i).le
  have hPos : 0 < orient (triangleKleinCorner 2) (triangleKleinCorner 0)
      (triangleKleinCorner 1) := by
    norm_num [triangleKleinCorner,orient,cross]
  have hThird : orient (triangleKleinCorner 2) (triangleKleinCorner 0)
      (kleinAction g (triangleKleinCorner 1)) < 0 := by
    change orient Complex.I (-Complex.I) (kleinAction g (triangleKleinCorner 1)) < 0
    simp [orient,cross]
    linarith only [hr₁]
  have hN' : ‖kleinAction g (triangleKleinCorner 1)‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using kleinAction_maps_closedDisk g (hq 1)
  have hP := (kleinAction_orient_sign_closed a _ _ _ (hN 2) (hN 0) (hN 1)).1
  have hDet : a.val.det = 1 := A.det_coe
  rw [hDet,one_pow,one_mul] at hP
  have hL := hP.mpr hPos
  have hNeg := (slKlein_orient_negative_iff A _ _ _ (hN 2) (hN 0) hN').mpr hThird
  rw [e0,e1,e2] at hL
  have hE := hR 1
  rw [f2] at hE
  rw [e0,e1,←hE] at hNeg
  exact ⟨hSame₀.symm,hSame₂.symm,hL,hNeg⟩

/-- On the same lift of an ordinary side pairing, the two shared ideal
vertices are exchanged, and the third vertices are strictly on opposite
sides of the original Klein seam. -/
theorem actual_finite_klein_seam_corners {c : Code} (D : DevelopingAtlas c)
    (v w : Vertex c) (j k : Fin 3) (hSide : AdjacentSides c v j w k)
    (S T P : SL(2,ℝ)) (hS : (QuotientGroup.mk S:PSL2) = D.chart v)
    (hT : (QuotientGroup.mk T:PSL2) = D.chart w) :
    let G (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P*S)) (triangleKleinCorner i)
    let H (i : Fin 3) := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P*T)) (triangleKleinCorner i)
    G j = H (k+1) ∧ G (j+1) = H k ∧
    0 < orient (G j) (G (j+1)) (G (j+2)) ∧
    orient (G j) (G (j+1)) (H (k+2)) < 0 := by
  let A := (P*S)*sideFrameSL j
  let B := (P*T)*sideFrameSL k
  let r := vertexCentre c v j + vertexCentre c w k
  let J := reversalSL r
  have hAB : (QuotientGroup.mk B:PSL2) = QuotientGroup.mk (A*J) := by
    have he := chart_step D v w j k hSide
    simp only [developingStep,seamMap,mul_inv_rev,inv_inv,reversal_inv_eq] at he
    change D.chart w = D.chart v*(sideFrame j*(reversal r*(sideFrame k)⁻¹)) at he
    dsimp only [A,B,J]
    simp only [QuotientGroup.mk_mul,hS,hT,he]
    change (QuotientGroup.mk P:PSL2) * (D.chart v*(sideFrame j*(reversal r*(sideFrame k)⁻¹))) *
      sideFrame k = (QuotientGroup.mk P:PSL2) * D.chart v * sideFrame j * reversal r
    group
  exact klein_seam_corners_of_transition (P*S) (P*T) j k r hAB

end WP.V5.Brownian.BC
