import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.MarkedFrickeNormalForms

/-! Near an original representation with an axial normalization pair, the
genuine canonical marked representative is reached by continuous reframing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.PantsConjugacyProof

local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

/-- Axial evaluation of an original fixed deck word is open in the actual
marked representation topology. -/
theorem isOpen_actual_marked_fricke_axial_word
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (a : Deck R.val) :
    IsOpen {ρ : MarkedRepresentation P L | IsAxial (ρ.val.hom a)} := by
  rw [isOpen_iff_mem_nhds]
  intro ρ h
  have hCont : Continuous (fun x : MarkedRepresentation P L => x.val.hom a) :=
    (continuous_representation_evaluation R a).comp continuous_subtype_val
  obtain ⟨C,_,hC⟩ := actual_axial_frame_continuous_locally hCont.continuousAt h
  filter_upwards [hC] with x hx
  obtain ⟨l,hl,hx⟩ := hx
  change IsAxial (x.val.hom a)
  rw [hx]
  exact SupportConjugation.isAxial_conjugate (C x : PSL2) _ (isAxial_actual_positive_diagonal l hl)

set_option maxHeartbeats 1300000 in
-- The chosen base frame, second lift, and their projective realization use one normalization.
/-- A normalized representative of the base marked class and an axial second
word give a continuous nearby normalization on the same actual representations. -/
theorem actual_marked_fricke_pair_normalization_locally
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ₀ : MarkedRepresentation P L) (a b : Deck R.val)
    (hB : IsAxial (ρ₀.val.hom b))
    (hNorm : ∃ σ : MarkedRepresentation P L, toMarkedClass σ = toMarkedClass ρ₀ ∧
      ActualMarkedFrickePairNormalized a b σ) :
    ∃ F : MarkedRepresentation P L → MarkedRepresentation P L, ContinuousAt F ρ₀ ∧
      ∀ᶠ ρ in 𝓝 ρ₀, toMarkedClass (F ρ) = toMarkedClass ρ ∧
        ActualMarkedFrickePairNormalized a b (F ρ) := by
  obtain ⟨σ,hσ,⟨l,M,hl,hM,ha,hb⟩⟩ := hNorm
  obtain ⟨c,hc⟩ := conjugate_of_marked_class_eq σ ρ₀ hσ
  obtain ⟨P₀,hP₀⟩ := QuotientGroup.mk_surjective c⁻¹
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hQ : q P₀ = c⁻¹ := hP₀
  let A (ρ : MarkedRepresentation P L) := ρ.val.hom a
  let B (ρ : MarkedRepresentation P L) := ρ.val.hom b
  have hAC : Continuous A := (continuous_representation_evaluation R a).comp continuous_subtype_val
  have hBC : Continuous B := (continuous_representation_evaluation R b).comp continuous_subtype_val
  have hAAt : A ρ₀ = (P₀ : PSL2) * (D l : PSL2) * (P₀ : PSL2)⁻¹ := by
    change ρ₀.val.hom a = q P₀ * (D l : PSL2) * (q P₀)⁻¹
    rw [hc,ha,hQ,inv_inv]
  have hBAt : B ρ₀ = q P₀ * q M * (q P₀)⁻¹ := by
    change ρ₀.val.hom b = q P₀ * q M * (q P₀)⁻¹
    change σ.val.hom b = q M at hb
    rw [hc,hb,hQ,inv_inv]
  obtain ⟨C,hC,hC₀,hFrame⟩ := actual_axial_frame_continuous_locally_through hAC.continuousAt P₀ l hl hAAt
  obtain ⟨v,hv,_,hLift⟩ := exists_continuousAt_axial_SL_lift (B ρ₀) hB
  let V (ρ : MarkedRepresentation P L) := v (B ρ)
  have hVC : ContinuousAt V ρ₀ := hv.comp' hBC.continuousAt
  have hV : ∀ᶠ ρ in 𝓝 ρ₀, (V ρ : PSL2) = B ρ := hBC.continuousAt.tendsto.eventually hLift
  have hV₀ : q (V ρ₀) = B ρ₀ := hV.self_of_nhds
  let Z := P₀⁻¹ * V ρ₀ * P₀
  have hZ : q Z = q M := by
    rw [show q Z = (q P₀)⁻¹ * q (V ρ₀) * q P₀ by simp only [Z,map_mul,map_inv],hV₀,hBAt]
    group
  have hZAbs : |Z 0 1| = 1 := by
    rcases sl_mk_eq_sign Z M hZ with h | h
    · rwa [h]
    · rw [h]
      simpa only [Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply,abs_neg] using hM
  have hNonzero : ((C ρ₀)⁻¹ * V ρ₀ * C ρ₀) 0 1 ≠ 0 := by
    rw [hC₀]
    change Z 0 1 ≠ 0
    apply abs_ne_zero.mp
    rw [hZAbs]
    exact one_ne_zero
  obtain ⟨G,hG,hPair⟩ := normalize_actual_fricke_pair_locally ρ₀ A B C V hC hVC hFrame hV hNonzero
  let F (ρ : MarkedRepresentation P L) := markedFrickeConjugate (q (G ρ))⁻¹ ρ
  have hQCont : Continuous q := QuotientGroup.continuous_mk
  have hF : ContinuousAt F ρ₀ := continuous_markedFrickeConjugate.continuousAt.comp'
    (((hQCont.continuousAt.comp' hG).inv).prodMk continuousAt_id)
  refine ⟨F,hF,?_⟩
  filter_upwards [hPair] with ρ hr
  obtain ⟨k,N,hk,hN,hGa,hGb⟩ := hr
  refine ⟨toMarkedClass_markedFrickeConjugate _ ρ,k,N,hk,hN,?_,?_⟩
  · change ρ.val.hom a = q (G ρ) * q (D k) * (q (G ρ))⁻¹ at hGa
    change (markedFrickeConjugate (q (G ρ))⁻¹ ρ).val.hom a = q (D k)
    rw [markedFrickeConjugate_hom,hGa]
    group
  · change ρ.val.hom b = q (G ρ) * q N * (q (G ρ))⁻¹ at hGb
    change (markedFrickeConjugate (q (G ρ))⁻¹ ρ).val.hom b = q N
    rw [markedFrickeConjugate_hom,hGb]
    group

end WP.V5.Local.BorderedSource
