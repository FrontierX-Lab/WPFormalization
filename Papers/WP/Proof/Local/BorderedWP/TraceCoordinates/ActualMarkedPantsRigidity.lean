import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PantsCharacterRigidity
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceLabelledMeridians
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceTripleAssembly
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrientedMarkedColumnSign

/-! The originally oriented marked pants character determines the represented
deck group, with the same labels and one orientation-preserving conjugator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.RootedHolonomy.PositiveFrame WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal (original_oriented_marked_matching_column_sign)

private theorem framed_partner_character
    (A B P : SL(2, ℝ)) (l : ℝ) (hA : A = P * diagonal l * P⁻¹) :
    let M := P⁻¹ * B * P
    Matrix.trace M.val = Matrix.trace B.val ∧
      Matrix.trace (diagonal l * M).val = Matrix.trace (A * B).val := by
  have hAB : diagonal l * (P⁻¹ * B * P) = P⁻¹ * (A * B) * (P⁻¹)⁻¹ := by
    rw [hA]
    group
  exact ⟨by simpa only [inv_inv] using trace_conjugate B P⁻¹,
    (congrArg (fun W : SL(2, ℝ) => Matrix.trace W.val) hAB).trans
      (trace_conjugate (A * B) P⁻¹)⟩

private theorem projective_framed_partner (B P : SL(2, ℝ)) :
    projectInFrame P (P⁻¹ * B * P) = (B : PSL2) := by
  change project (P * (P⁻¹ * B * P) * P⁻¹) = project B
  congr 1
  group

private theorem positive_diagonal_commute (l t : ℝ) : Commute (diagonal l) (diagonal t) := by
  rw [Commute,SemiconjBy,← WP.Geometry.HyperbolicCollar.diagonal_add,
    ← WP.Geometry.HyperbolicCollar.diagonal_add,add_comm]

private theorem reframe_with_matching_upper
    (l : ℝ) (hl : 0 < l) (B C : SL(2, ℝ))
    (hSign : 0 < B 0 1 * C 0 1)
    (hTrace : Matrix.trace B.val = Matrix.trace C.val)
    (hProd : Matrix.trace (diagonal l * B).val = Matrix.trace (diagonal l * C).val) :
    ∃ t : ℝ, B = (diagonal t)⁻¹ * C * diagonal t := by
  have hB : B 0 1 ≠ 0 := fun hz => hSign.ne' (by simp [hz])
  have hC : C 0 1 ≠ 0 := fun hz => hSign.ne' (by simp [hz])
  have hRatio : 0 < B 0 1 / C 0 1 := by
    have he : (B 0 1 * C 0 1) / (C 0 1)^2 = B 0 1 / C 0 1 := by
      field_simp
    rw [← he]
    exact div_pos hSign (sq_pos_of_ne_zero hC)
  let t := -Real.log (B 0 1 / C 0 1)
  let C' := (diagonal t)⁻¹ * C * diagonal t
  have hU : C' 0 1 = B 0 1 := by
    change ((diagonal t)⁻¹ * C * diagonal t) 0 1 = _
    rw [axial_diagonal_frame_upper_entry,show -t = Real.log (B 0 1 / C 0 1) by simp [t],
      Real.exp_log hRatio,div_mul_cancel₀ _ hC]
  have hTr : Matrix.trace C'.val = Matrix.trace C.val := by
    simpa only [C',inv_inv] using trace_conjugate C (diagonal t)⁻¹
  have he : diagonal l * C' =
      (diagonal t)⁻¹ * (diagonal l * C) * ((diagonal t)⁻¹)⁻¹ := by
    dsimp only [C']
    rw [inv_inv,← mul_assoc,← mul_assoc,(positive_diagonal_commute l t).inv_right.eq]
    group
  refine ⟨t,actual_signed_normalized_axial_second_matrix_eq l hl B C' hU.symm hB
      (hTrace.trans hTr.symm) ?_⟩
  rwa [he,trace_conjugate]

/-- Fixed length data force conjugacy of the actual original marked
representations on a reference pair of pants, including the all-cusp face. -/
theorem actual_original_pants_representations_conjugate
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (L : Fin 3 → ℝ)
    (rho sigma : MarkedRepresentation P L) :
    ∃ c : PSL2, ∀ d : Deck R.val, sigma.val.hom d = c⁻¹ * rho.val.hom d * c := by
  obtain ⟨E,i,j,hij,hi,hj⟩ := reference_labelled_meridians R P pants
  obtain ⟨b,hGen,hProd,hLabel,hNon⟩ := reference_triple_from_labelled_meridians R P E i j hij hi hj
  let a := b 0 * (b 1)⁻¹
  let x := 2 * Real.cosh (L 0 / 2)
  let y := 2 * Real.cosh (L 1 / 2)
  let z := 2 * Real.cosh (L 2 / 2)
  obtain ⟨A,B,hA,hB,hAt,hBt,hABt,_,_⟩ :=
    actual_pants_signed_character_axial_anchor R P L rho b hProd hLabel hNon
  obtain ⟨U,V,hU,hV,hUt,hVt,hUVt,_,_⟩ :=
    actual_pants_signed_character_axial_anchor R P L sigma b hProd hLabel hNon
  have hx : 2 ≤ x := by linarith [Real.one_le_cosh (L 0 / 2)]
  have hy : 2 ≤ y := by linarith [Real.one_le_cosh (L 1 / 2)]
  have hz : 2 ≤ z := by linarith [Real.one_le_cosh (L 2 / 2)]
  have ht : 2 < Matrix.trace A.val := by
    rw [hAt]
    change 2 < x * y + z
    nlinarith only [hx,hy,hz,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hsame : Matrix.trace A.val = Matrix.trace U.val := hAt.trans hUt.symm
  have hu : 2 < Matrix.trace U.val := hsame ▸ ht
  let l := traceLength A
  have hl : 0 < l := traceLength_pos A (by rwa [abs_of_pos (zero_lt_two.trans ht)])
  have hl' : traceLength U = l := by unfold l traceLength; rw [hsame]
  obtain ⟨P₁,hP⟩ := normal_form_of_trace_pos A ht
  obtain ⟨Q,hQ⟩ := normal_form_of_trace_pos U hu
  rw [hl'] at hQ
  change A = P₁ * diagonal l * P₁⁻¹ at hP
  let M := P₁⁻¹ * B * P₁
  let N := Q⁻¹ * V * Q
  obtain ⟨hM,hAM⟩ := framed_partner_character A B P₁ l hP
  obtain ⟨hN,hAN⟩ := framed_partner_character U V Q l hQ
  have hD : Matrix.trace (diagonal l).val = x * y + z :=
    (trace_conjugate (diagonal l) P₁).symm.trans ((congrArg (fun W : SL(2, ℝ) =>
      Matrix.trace W.val) hP).symm.trans hAt)
  have hMs := actual_pants_normalized_partner_signs l hl M x y z hx hy hz hD
    (hM.trans hBt) (hAM.trans hABt)
  have hNs := actual_pants_normalized_partner_signs l hl N x y z hx hy hz hD
    (hN.trans hVt) (hAN.trans hUVt)
  have hAr : rho.val.hom a = physicalAxisTranslation P₁ l := by
    change (A : PSL2) = rho.val.hom a at hA
    rw [← hA,hP]
    rfl
  have hAs : sigma.val.hom a = physicalAxisTranslation Q l := by
    change (U : PSL2) = sigma.val.hom a at hU
    rw [← hU,hQ]
    rfl
  have hBr : rho.val.hom (b 1) = projectInFrame P₁ M :=
    hB.symm.trans (projective_framed_partner B P₁).symm
  have hBs : sigma.val.hom (b 1) = projectInFrame Q N :=
    hV.symm.trans (projective_framed_partner V Q).symm
  have hMlo : M 1 0 ≠ 0 := fun h => hMs.2.2.ne (by rw [h,mul_zero])
  have hs := original_oriented_marked_matching_column_sign rho sigma a (b 1)
    P₁ Q M N l l hl hl hAr hAs hBr hBs (mul_ne_zero hMs.1.ne' hMlo)
  have hLower : 0 < M 1 0 * N 1 0 := by
    rw [show (M 0 0 * M 1 0) * (N 0 0 * N 1 0) =
      (M 0 0 * N 0 0) * (M 1 0 * N 1 0) by ring] at hs
    exact pos_of_mul_pos_right hs (mul_pos hMs.1 hNs.1).le
  have hUpper : 0 < M 0 1 * N 0 1 := by
    have hp := mul_pos_of_neg_of_neg hMs.2.2 hNs.2.2
    rw [show (M 0 1 * M 1 0) * (N 0 1 * N 1 0) =
      (M 0 1 * N 0 1) * (M 1 0 * N 1 0) by ring] at hp
    exact pos_of_mul_pos_left hp hLower.le
  obtain ⟨t,ht'⟩ := reframe_with_matching_upper l hl M N hUpper
    ((hM.trans hBt).trans (hN.trans hVt).symm)
    ((hAM.trans hABt).trans (hAN.trans hUVt).symm)
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  let F := Q * diagonal t
  have hF : F * diagonal l * F⁻¹ = Q * diagonal l * Q⁻¹ := by
    calc
      _ = Q * (diagonal t * diagonal l * (diagonal t)⁻¹) * Q⁻¹ := by dsimp [F]; group
      _ = _ := by
        rw [(positive_diagonal_commute t l).eq,mul_assoc (diagonal l),mul_inv_cancel,mul_one]
  have hFM : F * M * F⁻¹ = Q * N * Q⁻¹ := by rw [ht']; dsimp [F]; group
  let c := q (P₁ * F⁻¹)
  let f := (MulAut.conj c⁻¹).toMonoidHom.comp rho.val.hom
  have ha : sigma.val.hom a = f a := by
    change sigma.val.hom a = c⁻¹ * rho.val.hom a * (c⁻¹)⁻¹
    rw [hAr,hAs]
    change q (Q * diagonal l * Q⁻¹) = (q (P₁ * F⁻¹))⁻¹ *
      q (P₁ * diagonal l * P₁⁻¹) * ((q (P₁ * F⁻¹))⁻¹)⁻¹
    rw [← hF]
    simp only [map_mul,map_inv]
    group
  have hb : sigma.val.hom (b 1) = f (b 1) := by
    change sigma.val.hom (b 1) = c⁻¹ * rho.val.hom (b 1) * (c⁻¹)⁻¹
    rw [hBr,hBs]
    change q (Q * N * Q⁻¹) = (q (P₁ * F⁻¹))⁻¹ * q (P₁ * M * P₁⁻¹) *
      ((q (P₁ * F⁻¹))⁻¹)⁻¹
    rw [← hFM]
    simp only [map_mul,map_inv]
    group
  have h0 : sigma.val.hom (b 0) = f (b 0) := by
    calc
      sigma.val.hom (b 0) = sigma.val.hom (a * b 1) := by dsimp only [a]; group
      _ = f (a * b 1) := by simp only [map_mul,ha,hb]
      _ = f (b 0) := by dsimp only [a]; group
  have hall : sigma.val.hom = f := by
    apply MonoidHom.eq_of_eqOn_dense hGen
    rintro d (rfl | rfl)
    · exact h0
    · exact hb
  refine ⟨c,fun d => ?_⟩
  rw [hall]
  change c⁻¹ * rho.val.hom d * (c⁻¹)⁻¹ = _
  rw [inv_inv]

end WP.V5.Local.BorderedWP.TraceCoordinates
