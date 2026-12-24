import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralEndpoints
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths
import Papers.WP.Proof.Geometry.UpperTriangularDiscreteness

/-! Discreteness rules out a common fixed line for noncommuting peripheral holonomies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Function Filter Matrix
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicThin (unipotent_zero_of_upper_hyperbolic)
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicModel.Axial.AxisClassification

private def fullSLPreimage (Γ : Subgroup PSL2) : Subgroup SL(2,ℝ) :=
  Γ.comap (QuotientGroup.mk' (Subgroup.center SL(2,ℝ)))

private theorem fullSLPreimage_discrete (Γ : Subgroup PSL2) [DiscreteTopology Γ] :
    DiscreteTopology (fullSLPreimage Γ) := by
  let q (A : fullSLPreimage Γ) : Γ := ⟨QuotientGroup.mk A.val,A.property⟩
  have hq : Continuous q :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  let U := q ⁻¹' {1}
  let V := (Subtype.val : fullSLPreimage Γ → SL(2,ℝ)) ⁻¹' {-1}
  have hUV : U \ V = ({1} : Set (fullSLPreimage Γ)) := by
    ext A
    constructor
    · rintro ⟨hA,hNe⟩
      have h := congrArg Subtype.val (mem_singleton_iff.mp hA)
      rcases sl_mk_eq_sign A.val 1 h with h | h
      · exact mem_singleton_iff.mpr (Subtype.ext h)
      · exact (hNe (mem_singleton_iff.mpr h)).elim
    · rintro rfl
      refine ⟨rfl,?_⟩
      intro h
      have he : (1 : SL(2,ℝ)) = -1 := mem_singleton_iff.mp h
      have hv := congrArg (fun A : SL(2,ℝ) => A.val 0 0) he
      norm_num at hv
  apply discreteTopology_of_isOpen_singleton_one
  rw [← hUV]
  exact ((isOpen_discrete _).preimage hq).sdiff (isClosed_singleton.preimage continuous_subtype_val)

theorem firstColumn_mul (A Q : SL(2,ℝ)) :
    firstColumn (A * Q) = A.val.mulVec (firstColumn Q) := by
  ext i
  exact Matrix.mul_apply

theorem proportional_of_detPair_zero {x y : PlaneVector} (hx : x ≠ 0) (h : detPair x y = 0) :
    ∃ t : ℝ, y = t • x := by
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro he
      apply hx
      funext i
      fin_cases i
      · exact h0
      · exact he
    have hy : y 0 = 0 := by
      rw [detPair,h0,zero_mul,zero_sub,neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h1
    refine ⟨y 1 / x 1,?_⟩
    ext i
    fin_cases i
    · simp [h0,hy]
    · change y 1 = (y 1 / x 1) * x 1
      exact (div_mul_cancel₀ _ h1).symm
  · refine ⟨y 0 / x 0,?_⟩
    ext i
    fin_cases i
    · change y 0 = (y 0 / x 0) * x 0
      exact (div_mul_cancel₀ _ h0).symm
    · change y 1 = (y 0 / x 0) * x 1
      field_simp [h0]
      unfold detPair at h
      linarith only [h]

theorem eigen_of_proportional {A : SL(2,ℝ)} {x y : PlaneVector} {β : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : detPair x y = 0) (hA : A.val.mulVec y = β • y) :
    A.val.mulVec x = β • x := by
  obtain ⟨t,rfl⟩ := proportional_of_detPair_zero hx h
  have ht : t ≠ 0 := fun ho => hy (by simp [ho])
  rw [Matrix.mulVec_smul, smul_comm β t] at hA
  exact smul_right_injective (M := PlaneVector) ht hA

private theorem in_frame_firstColumn_eigen (B Q : SL(2,ℝ)) (β : ℝ)
    (h : B.val.mulVec (firstColumn Q) = β • firstColumn Q) :
    (Q⁻¹ * B * Q) 0 0 = β ∧ (Q⁻¹ * B * Q) 1 0 = 0 := by
  have he : firstColumn (Q⁻¹ * B * Q) = β • firstColumn (1 : SL(2,ℝ)) := by
    rw [mul_assoc,firstColumn_mul,firstColumn_mul,h,Matrix.mulVec_smul,← firstColumn_mul,inv_mul_cancel]
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  exact ⟨by simpa [firstColumn] using h0,by simpa [firstColumn] using h1⟩

private theorem upper_trace_two_is_unipotent (B : SL(2,ℝ))
    (he : B 1 0 = 0) (ht : Matrix.trace B.val = 2) : B = unipotent (B 0 1) := by
  have hd := B.property
  rw [Matrix.det_fin_two,he,mul_zero,sub_zero] at hd
  have ht' : B 0 0 + B 1 1 = 2 := by simpa [Matrix.trace_fin_two] using ht
  have h0 : B 0 0 = 1 := by
    nlinarith only [hd,ht',sq_nonneg (B 0 0 - 1),congrArg (fun x : ℝ => x * B 0 0) ht']
  have h1 : B 1 1 = 1 := by linarith
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent, h0, h1, he]

private theorem hyperbolic_frame_commute (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (A B Q : SL(2,ℝ)) (hA : A ∈ Γ) (hB : B ∈ Γ)
    (hN : A = Q * diagonal (traceLength A) * Q⁻¹) (hP : 0 < traceLength A)
    (β : ℝ) (hEig : B.val.mulVec (firstColumn Q) = β • firstColumn Q) : Commute A B := by
  let Γ' := conjugatedGroup Γ Q
  letI : DiscreteTopology Γ' := conjugatedGroup_discrete Γ Q
  let B' := Q⁻¹ * B * Q
  have hA' : diagonal (traceLength A) ∈ Γ' := by
    rw [mem_conjugatedGroup]
    exact hN ▸ hA
  have hB' : B' ∈ Γ' := by
    rw [mem_conjugatedGroup]
    have he : Q * B' * Q⁻¹ = B := by dsimp [B']; group
    rwa [he]
  have hLo : B' 1 0 = 0 := (in_frame_firstColumn_eigen B Q β hEig).2
  have hHi := upper_entry_zero_of_lower_entry_zero Γ' _ hP hA' B' hB' hLo
  have hD : Commute (diagonal (traceLength A)) B' := by
    apply Subtype.ext
    change (diagonal (traceLength A)).val * B'.val = B'.val * (diagonal (traceLength A)).val
    rw [diagonal_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,hLo,hHi,mul_comm]
  have hBB : B = Q * B' * Q⁻¹ := by dsimp [B']; group
  have he := congrArg (fun M : SL(2,ℝ) => Q * M * Q⁻¹) hD.eq
  change A * B = B * A
  rw [hN,hBB]
  calc
    _ = Q * (diagonal (traceLength A) * B') * Q⁻¹ := by group
    _ = Q * (B' * diagonal (traceLength A)) * Q⁻¹ := he
    _ = _ := by group

/-- Preserving the original positive fixed line in the actual discrete
group forces the two lifts to commute. This includes an original cusp line. -/
theorem commute_of_preserved_positive_line (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (A B Q : SL(2,ℝ))
    (hA : (QuotientGroup.mk A : PSL2) ∈ Γ) (hB : (QuotientGroup.mk B : PSL2) ∈ Γ)
    (htB : 2 ≤ Matrix.trace B.val)
    (hNA : (A = Q * diagonal (traceLength A) * Q⁻¹ ∧ 0 < traceLength A) ∨
      (∃ s : ℝ, s ≠ 0 ∧ A = Q * unipotent s * Q⁻¹))
    (β : ℝ) (hBline : B.val.mulVec (firstColumn Q) = β • firstColumn Q) :
    Commute A B := by
  let Λ := fullSLPreimage Γ
  letI : DiscreteTopology Λ := fullSLPreimage_discrete Γ
  have hAΛ : A ∈ Λ := hA
  have hBΛ : B ∈ Λ := hB
  rcases hNA with hNA | ⟨s,hs,hNA⟩
  · exact hyperbolic_frame_commute Λ A B Q hAΛ hBΛ hNA.1 hNA.2 β hBline
  let Λ' := conjugatedGroup Λ Q
  letI : DiscreteTopology Λ' := conjugatedGroup_discrete Λ Q
  let D := Q⁻¹ * B * Q
  have hDL : D 1 0 = 0 := (in_frame_firstColumn_eigen B Q β hBline).2
  have hTrace : Matrix.trace D.val = Matrix.trace B.val := by
    have hD : D = Q⁻¹ * B * (Q⁻¹)⁻¹ := by simp [D]
    rw [hD,trace_conjugate]
  have hU : unipotent s ∈ Λ' := by
    rw [mem_conjugatedGroup, ← hNA]
    exact hAΛ
  have hDmem : D ∈ Λ' := by
    rw [mem_conjugatedGroup]
    have he : Q * D * Q⁻¹ = B := by dsimp [D]; group
    rwa [he]
  have hDt : Matrix.trace D.val = 2 := by
    apply le_antisymm _ (hTrace ▸ htB)
    by_contra! h
    have hAbs : 2 < |Matrix.trace D.val| := by rwa [abs_of_pos (zero_lt_two.trans h)]
    exact hs (unipotent_zero_of_upper_hyperbolic Λ' D hDmem hDL hAbs s hU)
  have hD := upper_trace_two_is_unipotent D hDL hDt
  have hBB : B = Q * unipotent (D 0 1) * Q⁻¹ := by rw [← hD]; dsimp [D]; group
  have hComm : Commute (unipotent s) (unipotent (D 0 1)) := by
    apply Subtype.ext
    change (unipotent s).val * (unipotent (D 0 1)).val =
      (unipotent (D 0 1)).val * (unipotent s).val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unipotent,Matrix.mul_apply,Fin.sum_univ_two,add_comm]
  change A * B = B * A
  rw [hNA,hBB]
  calc
    _ = Q * (unipotent s * unipotent (D 0 1)) * Q⁻¹ := by group
    _ = Q * (unipotent (D 0 1) * unipotent s) * Q⁻¹ := by rw [hComm.eq]
    _ = _ := by group

#print axioms commute_of_preserved_positive_line

end WP.V5.Local.BorderedWP.TraceCoordinates
