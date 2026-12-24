import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ActualPantsCanonicalMatrix
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PantsCharacterRigidity
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceLabelledMeridians
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ReferenceTripleAssembly
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOrientedMarkedColumnSign
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedMarkedMixedPants
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.MarkedFrickeConjugation

/-! The same oriented original deck words have a continuously
normalized actual marked representative on the entire length orthant. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.RootedHolonomy.PositiveFrame
open WP.V5.BoundaryRelabelProposal (original_oriented_marked_matching_column_sign)

private theorem normalized_original_pants_pair
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (L : Fin 3 → ℝ)
    (rho : MarkedRepresentation P L) (b : Fin 3 → Deck R.val)
    (hProd : b 0 * b 1 * b 2 = 1)
    (hLabel : ∀ j, ∃ d : Deck R.val,
      b j = d * P.generator j * d⁻¹ ∨ b j = d * (P.generator j)⁻¹ * d⁻¹)
    (hNon : ¬ Commute (b 0) (b 1)) :
    let l := originalPantsAnchorLength L
    ∃ F M : SL(2, ℝ),
      rho.val.hom (b 0 * (b 1)⁻¹) = physicalAxisTranslation F l ∧
      rho.val.hom (b 1) = projectInFrame F M ∧
      Matrix.trace M.val = originalPantsLengthTrace L 1 ∧
      Matrix.trace (diagonal l * M).val = originalPantsLengthTrace L 0 ∧
      0 < M 0 0 ∧ M 0 1 * M 1 0 < 0 := by
  let l := originalPantsAnchorLength L
  let x := originalPantsLengthTrace L 0
  let y := originalPantsLengthTrace L 1
  let z := originalPantsLengthTrace L 2
  have hx := original_pants_length_trace_ge_two L 0
  have hy := original_pants_length_trace_ge_two L 1
  have hz := original_pants_length_trace_ge_two L 2
  obtain ⟨A,B,hA,hB,hAt,hBt,hABt,_,_⟩ :=
    actual_pants_signed_character_axial_anchor R P L rho b hProd hLabel hNon
  change Matrix.trace A.val = x*y+z at hAt
  have ht : 2 < Matrix.trace A.val := by
    rw [hAt]
    nlinarith only [hx,hy,hz,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hLen : traceLength A = l := by
    unfold traceLength l originalPantsAnchorLength
    rw [abs_of_pos (zero_lt_two.trans ht),hAt]
  obtain ⟨F,hF⟩ := normal_form_of_trace_pos A ht
  rw [hLen] at hF
  let M := F⁻¹ * B * F
  have hM₀ : Matrix.trace M.val = y := by
    calc
      _ = Matrix.trace B.val := by simpa only [M,inv_inv] using trace_conjugate B F⁻¹
      _ = y := hBt
  have hEq : diagonal l * M = F⁻¹ * (A * B) * (F⁻¹)⁻¹ := by rw [hF]; dsimp [M]; group
  have hM₁ : Matrix.trace (diagonal l * M).val = x := by
    rw [hEq,trace_conjugate,hABt]
    rfl
  have hD : Matrix.trace (diagonal l).val = x*y+z :=
    (trace_conjugate (diagonal l) F).symm.trans
      ((congrArg (fun C : SL(2, ℝ) => Matrix.trace C.val) hF).symm.trans hAt)
  have hS := actual_pants_normalized_partner_signs l (original_pants_anchor_length_pos L)
    M x y z hx hy hz hD hM₀ hM₁
  refine ⟨F,M,?_,?_,hM₀,hM₁,hS.1,hS.2.2⟩
  · rw [←hA,hF]
    rfl
  · rw [←hB]
    change project B = project (F*M*F⁻¹)
    congr 1
    dsimp only [M]
    group

private theorem matching_oriented_upper_sign
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 3} {L K : Fin 3 → ℝ}
    (rho : MarkedRepresentation P L) (sigma : MarkedRepresentation P K)
    (a b : Deck R.val) (F G M N : SL(2, ℝ)) (l k : ℝ) (hl : 0 < l) (hk : 0 < k)
    (hA : rho.val.hom a = physicalAxisTranslation F l)
    (hB : sigma.val.hom a = physicalAxisTranslation G k)
    (hM : rho.val.hom b = projectInFrame F M)
    (hN : sigma.val.hom b = projectInFrame G N)
    (hM₀ : 0 < M 0 0) (hN₀ : 0 < N 0 0)
    (hM₁ : M 0 1 * M 1 0 < 0) (hN₁ : N 0 1 * N 1 0 < 0) :
    0 < M 0 1 * N 0 1 := by
  have hLo : M 1 0 ≠ 0 := fun h => hM₁.ne (by rw [h,mul_zero])
  have hS := original_oriented_marked_matching_column_sign rho sigma a b F G M N l k
    hl hk hA hB hM hN (mul_ne_zero hM₀.ne' hLo)
  rw [show (M 0 0 * M 1 0) * (N 0 0 * N 1 0) =
    (M 0 0 * N 0 0) * (M 1 0 * N 1 0) by ring] at hS
  have hLower := pos_of_mul_pos_right hS (mul_pos hM₀ hN₀).le
  have hU := mul_pos_of_neg_of_neg hM₁ hN₁
  rw [show (M 0 1 * M 1 0) * (N 0 1 * N 1 0) =
    (M 0 1 * N 0 1) * (M 1 0 * N 1 0) by ring] at hU
  exact pos_of_mul_pos_left hU hLower.le

private theorem diagonal_frames_commute (s t : ℝ) : Commute (diagonal s) (diagonal t) := by
  rw [Commute,SemiconjBy,←WP.Geometry.HyperbolicCollar.diagonal_add,
    ←WP.Geometry.HyperbolicCollar.diagonal_add,add_comm]

private theorem exact_original_pants_representative_of_fixed_sign
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 3} (L : Fin 3 → ℝ)
    (rho : MarkedRepresentation P L) (a b : Deck R.val) (F M : SL(2, ℝ))
    (hA : rho.val.hom a = physicalAxisTranslation F (originalPantsAnchorLength L))
    (hB : rho.val.hom b = projectInFrame F M)
    (hM : Matrix.trace M.val = originalPantsLengthTrace L 1)
    (hAM : Matrix.trace (diagonal (originalPantsAnchorLength L) * M).val =
      originalPantsLengthTrace L 0)
    (e : ℝ) (he : e ≠ 0) (hSign : 0 < e * M 0 1) :
    ∃ sigma : MarkedRepresentation P L,
      sigma.val.hom a = project (diagonal (originalPantsAnchorLength L)) ∧
      sigma.val.hom b = project (originalPantsCanonicalPartner L e he) := by
  let l := originalPantsAnchorLength L
  have hu : M 0 1 ≠ 0 := fun h => hSign.ne' (by rw [h,mul_zero])
  have hRatio : 0 < e / M 0 1 := by
    have h : (e * M 0 1) / (M 0 1) ^ 2 = e / M 0 1 := by field_simp
    rw [←h]
    exact div_pos hSign (sq_pos_of_ne_zero hu)
  let t := -Real.log (e / M 0 1)
  let D := diagonal t
  have hComm : Commute (diagonal l) D := diagonal_frames_commute l t
  let M' := D⁻¹ * M * D
  let B := originalPantsCanonicalPartner L e he
  obtain ⟨hB₀,hB₁,hB₂⟩ := original_pants_canonical_partner_character L e he
  have hUp : M' 0 1 = e := by
    change ((diagonal t)⁻¹ * M * diagonal t) 0 1 = _
    rw [axial_diagonal_frame_upper_entry,show -t = Real.log (e / M 0 1) by simp [t],
      Real.exp_log hRatio,div_mul_cancel₀ _ hu]
  have hM' : Matrix.trace M'.val = originalPantsLengthTrace L 1 := by
    have h := trace_conjugate M D⁻¹
    simpa only [inv_inv,hM] using h
  have hAM' : Matrix.trace (diagonal l * M').val = originalPantsLengthTrace L 0 := by
    have he₁ : diagonal l * M' = D⁻¹ * (diagonal l * M) * (D⁻¹)⁻¹ := by
      dsimp only [M']
      rw [inv_inv,←mul_assoc,←mul_assoc,hComm.inv_right.eq]
      group
    rw [he₁,trace_conjugate]
    exact hAM
  have hSame : M' = B := actual_signed_normalized_axial_second_matrix_eq l
    (original_pants_anchor_length_pos L) M' B (hUp.trans hB₀.symm)
    (hUp.symm ▸ he) (hM'.trans hB₁.symm) (hAM'.trans hB₂.symm)
  let Q := F * D
  have hA' : rho.val.hom a = projectInFrame Q (diagonal l) := by
    rw [hA]
    change project (F*diagonal l*F⁻¹) = project (Q*diagonal l*Q⁻¹)
    congr 1
    calc
      _ = F*(diagonal l*(D*D⁻¹))*F⁻¹ := by rw [mul_inv_cancel,mul_one]
      _ = Q*diagonal l*Q⁻¹ := by
        dsimp only [Q]
        rw [mul_inv_rev,mul_assoc F D, hComm.symm.eq]
        group
  have hB' : rho.val.hom b = projectInFrame Q M' := by
    rw [hB]
    change project (F*M*F⁻¹) = project (Q*M'*Q⁻¹)
    congr 1
    dsimp [Q,M']
    group
  let sigma := markedFrickeConjugate (project Q⁻¹) rho
  have hReframe (w : Deck R.val) (U : SL(2, ℝ)) (h : rho.val.hom w = projectInFrame Q U) :
      sigma.val.hom w = project U := by
    rw [markedFrickeConjugate_hom,h,projectInFrame_eq,MulAut.conj_apply]
    simp only [map_inv]
    group
  have ha := hReframe a (diagonal l) hA'
  have hb := hReframe b M' hB'
  rw [hSame] at hb
  exact ⟨sigma,ha,hb⟩

set_option maxHeartbeats 2000000 in
-- The finite-group generation argument propagates continuity to every actual deck word.
/-- The same chosen original based words have a continuous marked
holonomy on the whole nonnegative trinion length family. -/
theorem exists_continuous_actual_marked_pants
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (E : ReferencePants R P 0) :
    let X := {L : Fin 3 → ℝ // ∀ i, 0 ≤ L i}
    ∃ rho : ∀ L : X, MarkedRepresentation P L.val, Continuous (fun L => (rho L).val) := by
  classical
  let X := {L : Fin 3 → ℝ // ∀ i, 0 ≤ L i}
  obtain ⟨M,i,j,hij,hi,hj⟩ := reference_labelled_meridians R P E
  obtain ⟨b,hGen,hProd,hLabel,hNon⟩ := reference_triple_from_labelled_meridians R P M i j hij hi hj
  let a : Deck R.val := b 0 * (b 1)⁻¹
  let S (L : X) : MarkedRepresentation P L.val :=
    (exists_actual_prescribed_marked_mixed_pants R P E L.val L.property).some
  let p (L : X) := originalPantsAnchorLength L.val
  have hNormalize (L : X) : ∃ F N : SL(2, ℝ),
      (S L).val.hom a = physicalAxisTranslation F (p L) ∧
      (S L).val.hom (b 1) = projectInFrame F N ∧
      Matrix.trace N.val = originalPantsLengthTrace L.val 1 ∧
      Matrix.trace (diagonal (p L) * N).val = originalPantsLengthTrace L.val 0 ∧
      0 < N 0 0 ∧ N 0 1 * N 1 0 < 0 :=
    normalized_original_pants_pair R P L.val (S L) b hProd hLabel hNon
  let L₀ : X := ⟨fun _ => 0,fun _ => le_rfl⟩
  obtain ⟨F₀,N₀,hA₀,hB₀,_,_,hEntry₀,hProd₀⟩ := hNormalize L₀
  let e := if 0 < N₀ 0 1 then (1 : ℝ) else -1
  have he : e ≠ 0 := by dsimp [e]; split <;> norm_num
  have hValues (L : X) : ∃ rho : MarkedRepresentation P L.val,
      rho.val.hom a = project (diagonal (p L)) ∧
      rho.val.hom (b 1) = project (originalPantsCanonicalPartner L.val e he) := by
    obtain ⟨F,N,hA,hB,hMr,hAMr,hEntry,hProduct⟩ := hNormalize L
    have hAnchor := matching_oriented_upper_sign (S L₀) (S L) a (b 1)
      F₀ F N₀ N (p L₀) (p L) (original_pants_anchor_length_pos L₀.val)
      (original_pants_anchor_length_pos L.val) hA₀ hA hB₀ hB hEntry₀ hEntry hProd₀ hProduct
    have hSign : 0 < e * N 0 1 := by
      rcases mul_pos_iff.mp hAnchor with ⟨h₀,h⟩ | ⟨h₀,h⟩
      · simpa only [e,ite_eq_left h₀,one_mul] using h
      · simpa only [e,ite_eq_right h₀.not_gt,neg_one_mul,neg_pos] using h
    exact exact_original_pants_representative_of_fixed_sign L.val (S L) a (b 1)
      F N hA hB hMr hAMr e he hSign
  choose rho hRho using hValues
  have hEvalA : Continuous (fun L : X => (rho L).val.hom a) := by
    have hh : (fun L : X => (rho L).val.hom a) = fun L => project (diagonal (p L)) :=
      funext fun L => (hRho L).1
    rw [hh]
    exact QuotientGroup.continuous_mk.comp
      (WP.V5.Local.AnnularBorel.continuous_physical_diagonal.comp
        (continuous_originalPantsAnchorLength.comp continuous_subtype_val))
  have hEvalB : Continuous (fun L : X => (rho L).val.hom (b 1)) := by
    have hh : (fun L : X => (rho L).val.hom (b 1)) =
        fun L => project (originalPantsCanonicalPartner L.val e he) :=
      funext fun L => (hRho L).2
    rw [hh]
    exact QuotientGroup.continuous_mk.comp
      ((continuous_originalPantsCanonicalPartner e he).comp continuous_subtype_val)
  have hEvalB₀ : Continuous (fun L : X => (rho L).val.hom (b 0)) := by
    have h : b 0 = a*b 1 := by dsimp [a]; group
    simp_rw [h,map_mul]
    exact hEvalA.mul hEvalB
  have hAny (w : Deck R.val) : Continuous (fun L : X => (rho L).val.hom w) := by
    have hw : w ∈ Subgroup.closure ({b 0,b 1} : Set (Deck R.val)) :=
      hGen.symm ▸ Subgroup.mem_top w
    induction hw using Subgroup.closure_induction with
    | mem w h =>
      rcases h with h | h
      · simpa only [h] using hEvalB₀
      · exact (Set.mem_singleton_iff.mp h).symm ▸ hEvalB
    | one => simpa only [map_one] using continuous_const (y := (1 : PSL2))
    | mul u v hu hv ihu ihv =>
      exact (ihu.mul ihv).congr (fun L => ((rho L).val.hom.map_mul u v).symm)
    | inv u hu ihu =>
      exact ihu.inv.congr (fun L => ((rho L).val.hom.map_inv u).symm)
  refine ⟨rho,?_⟩
  apply continuous_induced_rng.mpr
  exact continuous_pi hAny

end WP.V5.Local.BorderedWP.TraceCoordinates
