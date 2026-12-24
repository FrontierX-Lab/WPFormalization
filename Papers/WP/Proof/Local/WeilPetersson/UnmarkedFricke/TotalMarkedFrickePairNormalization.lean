import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTotalBorderedMarkingAction
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.MarkedFrickeNormalForms
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickePSLInvariant

/-! Normalize the same actual pair of deck words continuously while
keeping the full external-length face parameter of each representation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.PantsConjugacyProof
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (actual_fricke_postconjugates)

local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

/-- The actual marked projection of the full physical Fricke face. -/
abbrev totalMarkedProjection : TotalRepresentation P Z → TotalMarkedClass P Z :=
  Quot.mk (@TotalConjugate R n P Z)

private def totalFrickeConjugate (c : PSL2) (ρ : TotalRepresentation P Z) :
    TotalRepresentation P Z :=
  (actual_fricke_postconjugates P Z ρ c).choose

private theorem totalFrickeConjugate_length (c : PSL2) (ρ : TotalRepresentation P Z) :
    (totalFrickeConjugate P Z c ρ).val.1 = ρ.val.1 :=
  (actual_fricke_postconjugates P Z ρ c).choose_spec.2.2.1

private theorem totalFrickeConjugate_eval (c : PSL2) (ρ : TotalRepresentation P Z)
    (w : Deck R.val) :
    (totalFrickeConjugate P Z c ρ).val.2.hom w = c * ρ.val.2.hom w * c⁻¹ :=
  (actual_fricke_postconjugates P Z ρ c).choose_spec.2.2.2 w

private theorem totalMarkedProjection_totalFrickeConjugate (c : PSL2)
    (ρ : TotalRepresentation P Z) :
    totalMarkedProjection P Z (totalFrickeConjugate P Z c ρ) = totalMarkedProjection P Z ρ := by
  apply Quot.sound
  refine ⟨totalFrickeConjugate_length P Z c ρ, c, fun w => ?_⟩
  rw [totalFrickeConjugate_eval]
  group

private theorem continuous_totalFrickeConjugate :
    Continuous (fun p : PSL2 × TotalRepresentation P Z => totalFrickeConjugate P Z p.1 p.2) := by
  have hLength : Continuous (fun p : PSL2 × TotalRepresentation P Z =>
      (totalFrickeConjugate P Z p.1 p.2).val.1) := by
    simp_rw [totalFrickeConjugate_length]
    exact continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hRep : Continuous (fun p : PSL2 × TotalRepresentation P Z =>
      (totalFrickeConjugate P Z p.1 p.2).val.2) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro w
    change Continuous (fun p : PSL2 × TotalRepresentation P Z =>
      (totalFrickeConjugate P Z p.1 p.2).val.2.hom w)
    simp_rw [totalFrickeConjugate_eval]
    have h : Continuous (fun p : PSL2 × TotalRepresentation P Z => p.2.val.2.hom w) :=
      (continuous_representation_evaluation R w).comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    exact (continuous_fst.mul h).mul continuous_fst.inv
  exact (hLength.prodMk hRep).subtype_mk _

/-- Normalization of the literal two evaluated words is unchanged by
viewing a fixed-length representation in the full varying face. -/
def ActualTotalFrickePairNormalized (a b : Deck R.val) (ρ : TotalRepresentation P Z) : Prop :=
  ActualMarkedFrickePairNormalized a b
    (⟨ρ.val.2, ρ.property⟩ : BorderedWP.MarkedRepresentation P ρ.val.1.val)

theorem actual_totalFrickePairNormalized_unique (a b : Deck R.val)
    (ρ σ : TotalRepresentation P Z) (hρ : ActualTotalFrickePairNormalized P Z a b ρ)
    (hσ : ActualTotalFrickePairNormalized P Z a b σ)
    (h : totalMarkedProjection P Z ρ = totalMarkedProjection P Z σ) : ρ = σ := by
  obtain ⟨hL, hConj⟩ := (totalMarkedClass_rep_eq_iff P Z ρ σ).mp h
  rcases ρ with ⟨⟨L, ρ⟩, hρ'⟩
  rcases σ with ⟨⟨K, σ⟩, hσ'⟩
  change L = K at hL
  subst K
  let x : BorderedWP.MarkedRepresentation P L.val := ⟨ρ, hρ'⟩
  let y : BorderedWP.MarkedRepresentation P L.val := ⟨σ, hσ'⟩
  have hRep := actual_marked_fricke_pair_normalized_unique a b x y hρ hσ (Quot.sound hConj)
  exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val hRep))

set_option maxHeartbeats 1300000 in
-- Normalize both exact original holonomies in the same continuously chosen frame.
/-- Continuous local normalization in the true varying-length Fricke
space, keeping the actual marked class and its length parameter. -/
theorem actual_totalFrickePairNormalization_locally (ρ₀ : TotalRepresentation P Z)
    (a b : Deck R.val) (hB : IsAxial (ρ₀.val.2.hom b))
    (hNorm : ∃ σ : TotalRepresentation P Z,
      totalMarkedProjection P Z σ = totalMarkedProjection P Z ρ₀ ∧
        ActualTotalFrickePairNormalized P Z a b σ) :
    ∃ F : TotalRepresentation P Z → TotalRepresentation P Z, ContinuousAt F ρ₀ ∧
      ∀ᶠ ρ in 𝓝 ρ₀, totalMarkedProjection P Z (F ρ) = totalMarkedProjection P Z ρ ∧
        ActualTotalFrickePairNormalized P Z a b (F ρ) := by
  obtain ⟨σ, hσ, ⟨l, M, hl, hM, ha, hb⟩⟩ := hNorm
  obtain ⟨_, c, hc⟩ := (totalMarkedClass_rep_eq_iff P Z σ ρ₀).mp hσ
  obtain ⟨P₀, hP₀⟩ := QuotientGroup.mk_surjective c⁻¹
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hQ : q P₀ = c⁻¹ := hP₀
  let aVal (ρ : TotalRepresentation P Z) := ρ.val.2.hom a
  let bVal (ρ : TotalRepresentation P Z) := ρ.val.2.hom b
  have hAC : Continuous aVal := (continuous_representation_evaluation R a).comp
    (continuous_snd.comp continuous_subtype_val)
  have hBC : Continuous bVal := (continuous_representation_evaluation R b).comp
    (continuous_snd.comp continuous_subtype_val)
  have hAAt : aVal ρ₀ = q P₀ * q (D l) * (q P₀)⁻¹ := by
    change ρ₀.val.2.hom a = _
    change σ.val.2.hom a = q (D l) at ha
    rw [hc, ha, hQ, inv_inv]
  have hBAt : bVal ρ₀ = q P₀ * q M * (q P₀)⁻¹ := by
    change ρ₀.val.2.hom b = _
    change σ.val.2.hom b = q M at hb
    rw [hc, hb, hQ, inv_inv]
  obtain ⟨C, hC, hC₀, hFrame⟩ :=
    actual_axial_frame_continuous_locally_through hAC.continuousAt P₀ l hl hAAt
  obtain ⟨v, hv, _, hLift⟩ := exists_continuousAt_axial_SL_lift (bVal ρ₀) hB
  let V (ρ : TotalRepresentation P Z) := v (bVal ρ)
  have hVC : ContinuousAt V ρ₀ := hv.comp' hBC.continuousAt
  have hV : ∀ᶠ ρ in 𝓝 ρ₀, (V ρ : PSL2) = bVal ρ := hBC.continuousAt.tendsto.eventually hLift
  have hV₀ : q (V ρ₀) = bVal ρ₀ := hV.self_of_nhds
  let N := P₀⁻¹ * V ρ₀ * P₀
  have hN : q N = q M := by
    rw [show q N = (q P₀)⁻¹ * q (V ρ₀) * q P₀ by simp only [N, map_mul, map_inv], hV₀, hBAt]
    group
  have hNabs : |N 0 1| = 1 := by
    rcases sl_mk_eq_sign N M hN with h | h
    · rwa [h]
    · rw [h]
      simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, abs_neg] using hM
  have hNZ : ((C ρ₀)⁻¹ * V ρ₀ * C ρ₀) 0 1 ≠ 0 := by
    rw [hC₀]
    change N 0 1 ≠ 0
    exact abs_ne_zero.mp (hNabs.trans_ne one_ne_zero)
  obtain ⟨F, hF, hPair⟩ := normalize_actual_fricke_pair_locally ρ₀ aVal bVal
    C V hC hVC hFrame hV hNZ
  let J (ρ : TotalRepresentation P Z) := totalFrickeConjugate P Z (q (F ρ))⁻¹ ρ
  have hQCont : Continuous q := QuotientGroup.continuous_mk
  have hJ : ContinuousAt J ρ₀ := (continuous_totalFrickeConjugate P Z).continuousAt.comp'
    (((hQCont.continuousAt.comp' hF).inv).prodMk continuousAt_id)
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hPair] with ρ hρ
  obtain ⟨k, N, hk, hN, hA, hB⟩ := hρ
  refine ⟨totalMarkedProjection_totalFrickeConjugate P Z _ ρ, k, N, hk, hN, ?_, ?_⟩
  · change ρ.val.2.hom a = q (F ρ) * q (D k) * (q (F ρ))⁻¹ at hA
    change (J ρ).val.2.hom a = q (D k)
    rw [totalFrickeConjugate_eval, hA]
    group
  · change ρ.val.2.hom b = q (F ρ) * q N * (q (F ρ))⁻¹ at hB
    change (J ρ).val.2.hom b = q N
    rw [totalFrickeConjugate_eval, hB]
    group

end WP.V5.Local.BorderedSource
