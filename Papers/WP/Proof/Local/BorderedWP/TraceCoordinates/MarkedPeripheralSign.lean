import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CommonFixedLine
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.IdealSeparation
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralTriple
import Papers.WP.Proof.Topology.PeriodicPath.PeriodicPathContinuity

/-! The fixed-line separation gives the sign of the marked peripheral product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Filter Matrix Function
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicBoundary
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Topology.PeriodicPathLift

local notation "q" => QuotientGroup.mk' (Subgroup.center SL(2,ℝ))

private structure EndpointFrame (A : SL(2,ℝ)) where
  Q : SL(2,ℝ)
  slope : ℝ
  slope_pos : 0 < slope
  eigen : A.val.mulVec (firstColumn Q) = slope • firstColumn Q
  normal : (A = Q * diagonal (traceLength A) * Q⁻¹ ∧ 0 < traceLength A) ∨
    (∃ s : ℝ, s ≠ 0 ∧ A = Q * unipotent s * Q⁻¹)
  tends : ∀ (G : C(ℝ,ℍ)) (P : SL(2,ℝ)), (∀ t, G (t+1) = A • G t) →
    Tendsto (fun t => cayley (P • G t)) atTop (𝓝 (axisCurve (P * Q) 1))

private def EndpointFrame.construct (A : SL(2,ℝ))
    (ht : 2 ≤ Matrix.trace A.val) (hNe : A ≠ 1) : EndpointFrame A := by
  choose Q slope hPos he hM hLim using exists_periodic_positive_endpoint A ht hNe
  exact ⟨Q,slope,hPos,he,hM,hLim⟩

private abbrev EndpointFrame.point {A : SL(2,ℝ)} (F : EndpointFrame A) : PlaneVector := firstColumn F.Q

private theorem winding_pair_noncommutation {H : Type*} [Group H] (a b c : H)
    (h : a*b*c=1) (hN : ¬Commute a b) :
    ¬ Commute a c ∧ ¬ Commute b c ∧
      ¬ Commute a (b*c*b⁻¹) ∧ ¬ Commute b (b*c*b⁻¹) := by
  have hc : c = (a*b)⁻¹ := by
    apply mul_left_cancel (a := a*b)
    rw [h,mul_inv_cancel]
  have hB : b = a⁻¹*c⁻¹ := by rw [hc,inv_inv]; group
  have hA : a = c⁻¹*b⁻¹ := by rw [hc,inv_inv]; group
  have he : b*c*b⁻¹ = a⁻¹*b⁻¹ := by rw [hc]; group
  refine ⟨fun hc => hN ?_,fun hc => hN ?_,fun hc => hN ?_,fun hc => hN ?_⟩
  · rw [hB]
    exact Commute.mul_right (Commute.refl a).inv_right hc.inv_right
  · rw [hA]
    exact (Commute.mul_right hc.inv_right (Commute.refl b).inv_right).symm
  · have hq : b = (a*(b*c*b⁻¹))⁻¹ := by rw [he]; group
    rw [hq]
    exact (Commute.mul_right (Commute.refl a) hc).inv_right
  · have hq : a = ((b*c*b⁻¹)*b)⁻¹ := by rw [he]; group
    rw [hq]
    exact (Commute.mul_right hc (Commute.refl b)).inv_right.symm

private theorem projective_normalized_four_lines
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (X : Fin 3 → SL(2,ℝ))
    (hΓ : ∀ i, q (X i) ∈ Γ) (ht : ∀ i, 2 ≤ Matrix.trace (X i).val)
    (h : q (X 0) * q (X 1) * q (X 2) = 1) (hN : ¬Commute (q (X 0)) (q (X 1)))
    (F : ∀ i, EndpointFrame (X i)) :
    let v : Fin 4 → PlaneVector := ![(F 0).point,(F 1).point,(F 2).point,(X 1).val.mulVec (F 2).point]
    ∀ i j, i ≠ j → detPair (v i) (v j) ≠ 0 := by
  let A := X 0
  let B := X 1
  let C := X 2
  let E := B*C*B⁻¹
  let a := (F 0).point
  let b := (F 1).point
  let c := (F 2).point
  let d := B.val.mulVec c
  have hd : d ≠ 0 := mulVec_ne_zero B (firstColumn_ne_zero (F 2).Q)
  have hEq : E*B = B*C := by dsimp only [E]; group
  have hE : E.val.mulVec d = (F 2).slope • d := by
    change E.val.mulVec (B.val.mulVec c) = (F 2).slope • (B.val.mulVec c)
    rw [Matrix.mulVec_mulVec,← Matrix.SpecialLinearGroup.coe_mul,hEq,
      Matrix.SpecialLinearGroup.coe_mul,← Matrix.mulVec_mulVec,(F 2).eigen,Matrix.mulVec_smul]
  have hEΓ : q E ∈ Γ := by
    change q (B * C * B⁻¹) ∈ Γ
    rw [map_mul,map_mul,map_inv]
    exact Γ.mul_mem (Γ.mul_mem (hΓ 1) (hΓ 2)) (Γ.inv_mem (hΓ 1))
  have htE : 2 ≤ Matrix.trace E.val := by
    change 2 ≤ Matrix.trace (B * C * B⁻¹).val
    rw [trace_conjugate]
    exact ht 2
  obtain ⟨hAC,hBC,hAE,hBE⟩ := winding_pair_noncommutation (q A) (q B) (q C) h hN
  have hAB : detPair a b ≠ 0 := by
    intro hD
    have hbA := eigen_of_proportional (firstColumn_ne_zero (F 0).Q)
      (firstColumn_ne_zero (F 1).Q) (show detPair a b = 0 from hD) (F 1).eigen
    exact hN ((commute_of_preserved_positive_line Γ A B _ (hΓ 0) (hΓ 1) (ht 1) (F 0).normal _ hbA).map q)
  have hAC' : detPair a c ≠ 0 := by
    intro hD
    have hcA := eigen_of_proportional (firstColumn_ne_zero (F 0).Q)
      (firstColumn_ne_zero (F 2).Q) (show detPair a c = 0 from hD) (F 2).eigen
    exact hAC ((commute_of_preserved_positive_line Γ A C _ (hΓ 0) (hΓ 2) (ht 2) (F 0).normal _ hcA).map q)
  have hBC' : detPair b c ≠ 0 := by
    intro hD
    have hcB := eigen_of_proportional (firstColumn_ne_zero (F 1).Q)
      (firstColumn_ne_zero (F 2).Q) (show detPair b c = 0 from hD) (F 2).eigen
    exact hBC ((commute_of_preserved_positive_line Γ B C _ (hΓ 1) (hΓ 2) (ht 2) (F 1).normal _ hcB).map q)
  have hAE' : detPair a d ≠ 0 := by
    intro hD
    have hdA := eigen_of_proportional (firstColumn_ne_zero (F 0).Q) hd
      (show detPair a d = 0 from hD) hE
    have he := (commute_of_preserved_positive_line Γ A E _ (hΓ 0) hEΓ htE (F 0).normal _ hdA).map q
    change Commute (q A) (q (B * C * B⁻¹)) at he
    rw [map_mul,map_mul,map_inv] at he
    exact hAE he
  have hBE' : detPair b d ≠ 0 := by
    intro hD
    have hdB := eigen_of_proportional (firstColumn_ne_zero (F 1).Q) hd
      (show detPair b d = 0 from hD) hE
    have he := (commute_of_preserved_positive_line Γ B E _ (hΓ 1) hEΓ htE (F 1).normal _ hdB).map q
    change Commute (q B) (q (B * C * B⁻¹)) at he
    rw [map_mul,map_mul,map_inv] at he
    exact hBE he
  have hCE' : detPair c d ≠ 0 := by
    intro hD
    obtain ⟨β,hβ⟩ := proportional_of_detPair_zero (firstColumn_ne_zero (F 2).Q)
      (show detPair c d = 0 from hD)
    exact hBC ((commute_of_preserved_positive_line Γ C B _ (hΓ 2) (hΓ 1)
      (ht 1) (F 2).normal β hβ).map q).symm
  dsimp only
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact (hij rfl).elim
    | exact hAB
    | exact hAC'
    | exact hBC'
    | exact hAE'
    | exact hBE'
    | exact hCE'
    | exact fun he => hAB (by rwa [detPair_swap,neg_eq_zero] at he)
    | exact fun he => hAC' (by rwa [detPair_swap,neg_eq_zero] at he)
    | exact fun he => hBC' (by rwa [detPair_swap,neg_eq_zero] at he)
    | exact fun he => hAE' (by rwa [detPair_swap,neg_eq_zero] at he)
    | exact fun he => hBE' (by rwa [detPair_swap,neg_eq_zero] at he)
    | exact fun he => hCE' (by rwa [detPair_swap,neg_eq_zero] at he)

private def seedPath (A : SL(2,ℝ)) : Path UpperHalfPlane.I (A • UpperHalfPlane.I) :=
  PathConnectedSpace.somePath _ _

private theorem seedPath_period (A : SL(2,ℝ)) :
    (seedPath A).toContinuousMap 1 = (Homeomorph.smul A) ((seedPath A).toContinuousMap 0) :=
  (seedPath A).target.trans (congrArg (fun z : ℍ => A • z) (seedPath A).source).symm

private def periodicRay (A : SL(2,ℝ)) : C(ℝ,ℍ) :=
  periodicExtension (Homeomorph.smul A) (seedPath A).toContinuousMap (seedPath_period A)

private theorem periodicRay_add_one (A : SL(2,ℝ)) : ∀ t, periodicRay A (t+1) = A • periodicRay A t :=
  periodicExtension_add_one _ _ (seedPath_period A)

private theorem EndpointFrame.projective_limit {A : SL(2,ℝ)} (F : EndpointFrame A)
    (G : C(ℝ,ℍ)) (P : SL(2,ℝ)) (hG : ∀ t, G (t+1) = A • G t) :
    Tendsto (fun t => cayley (P • G t)) atTop (𝓝 (projectiveCirclePoint (P.val.mulVec F.point))) := by
  have h := F.tends G P hG
  rwa [axisCurve_one_projectiveCirclePoint,firstColumn_mul] at h

private theorem projection_action_compatible (A B : SL(2,ℝ)) (e : ℍ ≃ₜ ℍ)
    (h : ∀ z : ℍ, e (q A • z) = q B • e z) :
    ∀ z : ℍ, e (A • z) = B • e z := h

/-- An actual equivariant marking from a three-cusp peripheral triple carries its
negative central product sign to every marked mix of cusp and axial ends. -/
theorem marked_peripheral_product_trace_negative
    (Γ Δ : Subgroup PSL2) [DiscreteTopology Γ] [DiscreteTopology Δ]
    (X Y : Fin 3 → SL(2,ℝ)) (hΓ : ∀ i, q (X i) ∈ Γ) (hΔ : ∀ i, q (Y i) ∈ Δ)
    (hX : ∀ i, Matrix.trace (X i).val = 2) (hY : ∀ i, 2 ≤ Matrix.trace (Y i).val)
    (hNX : ∀ i, X i ≠ 1) (hNY : ∀ i, Y i ≠ 1)
    (hXprod : q (X 0) * q (X 1) * q (X 2) = 1) (hYprod : q (Y 0) * q (Y 1) * q (Y 2) = 1)
    (hXnon : ¬Commute (q (X 0)) (q (X 1))) (hYnon : ¬Commute (q (Y 0)) (q (Y 1)))
    (e : ℍ ≃ₜ ℍ) (he : ∀ i z, e (q (X i) • z) = q (Y i) • e z) :
    Matrix.trace (Y 0 * Y 1).val < 0 := by
  let F i := EndpointFrame.construct (X i) (hX i).ge (hNX i)
  let J i := EndpointFrame.construct (Y i) (hY i) (hNY i)
  let u : Fin 4 → PlaneVector := ![(F 0).point,(F 1).point,(F 2).point,(X 1).val.mulVec (F 2).point]
  let v : Fin 4 → PlaneVector := ![(J 0).point,(J 1).point,(J 2).point,(Y 1).val.mulVec (J 2).point]
  have hU : ∀ i, u i ≠ 0 := by
    intro i
    fin_cases i
    · exact firstColumn_ne_zero (F 0).Q
    · exact firstColumn_ne_zero (F 1).Q
    · exact firstColumn_ne_zero (F 2).Q
    · exact mulVec_ne_zero _ (firstColumn_ne_zero (F 2).Q)
  have hV : ∀ i, v i ≠ 0 := by
    intro i
    fin_cases i
    · exact firstColumn_ne_zero (J 0).Q
    · exact firstColumn_ne_zero (J 1).Q
    · exact firstColumn_ne_zero (J 2).Q
    · exact mulVec_ne_zero _ (firstColumn_ne_zero (J 2).Q)
  have hDu := projective_normalized_four_lines Γ X hΓ (fun i => (hX i).ge) hXprod hXnon F
  have hDv := projective_normalized_four_lines Δ Y hΔ hY hYprod hYnon J
  have hXP : q (X 0 * X 1) = q ((X 2)⁻¹) := by
    rw [map_mul,map_inv]
    exact eq_inv_of_mul_eq_one_left hXprod
  have hXab : |Matrix.trace (X 0 * X 1).val| = 2 := by
    rw [abs_trace_eq_of_projective_eq _ _ hXP,Uniqueness.trace_inv,hX,abs_of_nonneg (by norm_num)]
  have hXabneg : Matrix.trace (X 0 * X 1).val = -2 :=
    trace_mul_neg_of_trace_two_pair _ _ (hX 0) (hX 1) hXab
      (fun hCom => hXnon (hCom.map q))
  have hXcenter : X 0 * X 1 * X 2 = -1 := by
    have heQ : q (X 0 * X 1 * X 2) = q 1 := by simpa only [map_mul,map_one] using hXprod
    rcases sl_mk_eq_sign (X 0 * X 1 * X 2) 1 heQ with ht | ht
    · have hAB : X 0 * X 1 = (X 2)⁻¹ := eq_inv_of_mul_eq_one_left ht
      rw [hAB,Uniqueness.trace_inv,hX] at hXabneg
      norm_num at hXabneg
    · exact ht
  have hUCT := central_sign_eq_projective_separation (X 0) (X 1) (X 2)
    (F 0).point (F 1).point (F 2).point (F 0).slope (F 1).slope (F 2).slope (-1)
    (F 0).eigen (F 1).eigen (F 2).eigen (by rw [hXcenter,Matrix.SpecialLinearGroup.coe_neg]; simp)
  have hUAlt : lineSeparation (u 0) (u 1) (u 2) (u 3) < 0 := by
    have hL := mul_pos (F 1).slope_pos (F 2).slope_pos
    have hR : ((F 0).slope * -1) * (detPair (F 0).point (F 2).point)^2 *
        (detPair (F 1).point (F 2).point)^2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (F 0).slope_pos (by norm_num))
        (sq_pos_of_ne_zero (hDu 0 2 (by decide)))) (sq_pos_of_ne_zero (hDu 1 2 (by decide)))
    by_contra! h
    change (F 1).slope * (F 2).slope * lineSeparation (u 0) (u 1) (u 2) (u 3) = _ at hUCT
    exact hR.not_ge (by rw [← hUCT]; exact mul_nonneg hL.le h)
  let g : Fin 4 → C(ℝ,ℍ) :=
    ![periodicRay (X 0), periodicRay (X 1), periodicRay (X 2),
      ⟨fun t => X 1 • periodicRay (X 2) t,
        (Homeomorph.smul (X 1)).continuous.comp (periodicRay (X 2)).continuous⟩]
  have hSrc (i : Fin 4) : Tendsto (fun t => cayley (g i t)) atTop (𝓝 (projectiveCirclePoint (u i))) := by
    fin_cases i
    · change Tendsto (fun t => cayley (periodicRay (X 0) t)) atTop (𝓝 (projectiveCirclePoint (F 0).point))
      simpa only [one_smul,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mulVec] using
        (F 0).projective_limit (periodicRay (X 0)) 1 (periodicRay_add_one (X 0))
    · change Tendsto (fun t => cayley (periodicRay (X 1) t)) atTop (𝓝 (projectiveCirclePoint (F 1).point))
      simpa only [one_smul,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mulVec] using
        (F 1).projective_limit (periodicRay (X 1)) 1 (periodicRay_add_one (X 1))
    · change Tendsto (fun t => cayley (periodicRay (X 2) t)) atTop (𝓝 (projectiveCirclePoint (F 2).point))
      simpa only [one_smul,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mulVec] using
        (F 2).projective_limit (periodicRay (X 2)) 1 (periodicRay_add_one (X 2))
    · exact (F 2).projective_limit (periodicRay (X 2)) (X 1) (periodicRay_add_one (X 2))
  let L (i : Fin 3) : C(ℝ,ℍ) := ⟨fun t => e (periodicRay (X i) t),e.continuous.comp (periodicRay (X i)).continuous⟩
  have hP (i : Fin 3) (t : ℝ) : L i (t+1) = Y i • L i t := by
    change e (periodicRay (X i) (t+1)) = Y i • e (periodicRay (X i) t)
    rw [periodicRay_add_one]
    exact projection_action_compatible _ _ e (he i) _
  have hTgt (i : Fin 4) (P : SL(2,ℝ)) :
      Tendsto (fun t => cayley (P • e (g i t))) atTop (𝓝 (projectiveCirclePoint (P.val.mulVec (v i)))) := by
    fin_cases i
    · exact (J 0).projective_limit (L 0) P (hP 0)
    · exact (J 1).projective_limit (L 1) P (hP 1)
    · exact (J 2).projective_limit (L 2) P (hP 2)
    · convert (J 2).projective_limit (L 2) (P * Y 1) (hP 2) using 1
      · funext t
        apply congrArg cayley
        change P • e (X 1 • periodicRay (X 2) t) = (P * Y 1) • e (periodicRay (X 2) t)
        rw [projection_action_compatible _ _ e (he 1), mul_smul]
      · change 𝓝 (projectiveCirclePoint (P.val.mulVec ((Y 1).val.mulVec (J 2).point))) =
          𝓝 (projectiveCirclePoint ((P * Y 1).val.mulVec (J 2).point))
        rw [Matrix.mulVec_mulVec]
        rfl
  have hVAlt := ideal_pairing_negative_of_marking e g u v hU hV hDu hDv hSrc hTgt hUAlt
  have hYcenter : Y 0 * Y 1 * Y 2 = -1 := by
    have heQ : q (Y 0 * Y 1 * Y 2) = q 1 := by simpa only [map_mul,map_one] using hYprod
    rcases sl_mk_eq_sign (Y 0 * Y 1 * Y 2) 1 heQ with ht | ht
    · have hp := central_sign_eq_projective_separation (Y 0) (Y 1) (Y 2)
        (J 0).point (J 1).point (J 2).point (J 0).slope (J 1).slope (J 2).slope 1
        (J 0).eigen (J 1).eigen (J 2).eigen (by rw [ht]; simp)
      have hL := mul_pos (J 1).slope_pos (J 2).slope_pos
      have hR := mul_pos (J 0).slope_pos
        (mul_pos (sq_pos_of_ne_zero (hDv 0 2 (by decide))) (sq_pos_of_ne_zero (hDv 1 2 (by decide))))
      change (J 1).slope * (J 2).slope * lineSeparation (v 0) (v 1) (v 2) (v 3) = _ at hp
      exact ((mul_neg_of_pos_of_neg hL hVAlt).not_ge (by rw [hp,mul_one,mul_assoc]; exact hR.le)).elim
    · exact ht
  have hYY : Y 0 * Y 1 = -((Y 2)⁻¹) := by
    calc
      _ = (Y 0 * Y 1 * Y 2) * (Y 2)⁻¹ := by group
      _ = _ := by rw [hYcenter,neg_one_mul]
  rw [hYY,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,Uniqueness.trace_inv]
  linarith [hY 2]

#print axioms marked_peripheral_product_trace_negative

end WP.V5.Local.BorderedWP.TraceCoordinates
