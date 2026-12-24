import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalNormalizedFrickePair
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.MarkedFrickeConjugation
import Papers.WP.Proof.Local.SupportConjugation.Words

/-! On their genuine normalization domains, pairs of original deck words
pick unique actual representatives of marked Fricke points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Spectral.PantsConjugacyProof
open WP.Geometry.HyperbolicModel.Axial

local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal

/-- Positive oriented diagonal period matrices are genuinely axial in PSL. -/
theorem isAxial_actual_positive_diagonal (L : ℝ) (hL : 0 < L) : IsAxial (D L : PSL2) := by
  apply (isAxial_mk_iff (D L)).mpr
  rw [trace_diagonal, abs_of_pos (mul_pos (by norm_num) (Real.cosh_pos _))]
  have h := Real.one_lt_cosh.mpr (half_pos hL).ne'
  linarith only [h]

/-- An original local axial frame can be chosen through any specified true
positive oriented frame at the reference holonomy. -/
theorem actual_axial_frame_continuous_locally_through {X : Type*} [TopologicalSpace X]
    {A : X → PSL2} {s₀ : X} (hA : ContinuousAt A s₀) (C₀ : SL(2, ℝ)) (L₀ : ℝ) (hL₀ : 0 < L₀)
    (hAt : A s₀ = (C₀ : PSL2) * (D L₀ : PSL2) * (C₀ : PSL2)⁻¹) :
    ∃ C : X → SL(2, ℝ), ContinuousAt C s₀ ∧ C s₀ = C₀ ∧ ∀ᶠ s in 𝓝 s₀,
      ∃ L : ℝ, 0 < L ∧ A s = (C s : PSL2) * (D L : PSL2) * (C s : PSL2)⁻¹ := by
  have hAx : IsAxial (A s₀) := hAt.symm ▸
    SupportConjugation.isAxial_conjugate (C₀ : PSL2) _ (isAxial_actual_positive_diagonal L₀ hL₀)
  obtain ⟨C,hC,hFrame⟩ := actual_axial_frame_continuous_locally hA hAx
  obtain ⟨L,hL,hLAt⟩ := hFrame.self_of_nhds
  let Q := (C s₀)⁻¹ * C₀
  let π : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hπAt : A s₀ = π C₀ * π (D L₀) * (π C₀)⁻¹ := hAt
  have hπLAt : A s₀ = π (C s₀) * π (D L) * (π (C s₀))⁻¹ := hLAt
  have hQ : (D L : PSL2) = (Q * D L₀ * Q⁻¹ : SL(2, ℝ)) := by
    change π (D L) = π (Q * D L₀ * Q⁻¹)
    rw [map_mul,map_mul,map_inv]
    calc
      π (D L) = (π (C s₀))⁻¹ * A s₀ * π (C s₀) := by rw [hπLAt]; group
      _ = _ := by rw [hπAt]; simp only [Q,map_mul,map_inv]; group
  obtain ⟨_,h01,h10⟩ := projective_axial_frame_diagonal L L₀ hL hL₀ Q hQ
  let E (s : X) := C s * Q
  refine ⟨E,hC.mul continuousAt_const,by dsimp [E,Q]; group,?_⟩
  filter_upwards [hFrame] with s hs
  obtain ⟨l,hl,hEq⟩ := hs
  refine ⟨l,hl,?_⟩
  have hComm := (axial_diagonal_commute_of_offDiagonal_zero l Q h01 h10).map π
  change A s = π (E s) * π (D l) * (π (E s))⁻¹
  rw [hEq]
  change π (C s) * π (D l) * (π (C s))⁻¹ = _
  rw [show π (E s) = π (C s) * π Q from map_mul π _ _]
  calc
    _ = π (C s) * (π (D l) * π Q) * (π Q)⁻¹ * (π (C s))⁻¹ := by group
    _ = π (C s) * (π Q * π (D l)) * (π Q)⁻¹ * (π (C s))⁻¹ := by rw [hComm.eq]
    _ = _ := by group

/-- The pair is read in the actual same normalized holonomy, with the upper
entry of a genuine second matrix lift of absolute value one. -/
def ActualMarkedFrickePairNormalized
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (a b : Deck R.val) (ρ : MarkedRepresentation P L) : Prop :=
  ∃ (l : ℝ) (B : SL(2, ℝ)), 0 < l ∧ |B 0 1| = 1 ∧
    ρ.val.hom a = (D l : PSL2) ∧ ρ.val.hom b = (B : PSL2)

/-- Two actual normalized holonomies in the same original marked class are equal. -/
theorem actual_marked_fricke_pair_normalized_unique
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (a b : Deck R.val) (ρ σ : MarkedRepresentation P L)
    (hρ : ActualMarkedFrickePairNormalized a b ρ) (hσ : ActualMarkedFrickePairNormalized a b σ)
    (hEq : toMarkedClass ρ = toMarkedClass σ) : ρ = σ := by
  obtain ⟨l,B,hl,hB,hρa,hρb⟩ := hρ
  obtain ⟨m,C,hm,hC,hσa,hσb⟩ := hσ
  obtain ⟨c,hc⟩ := conjugate_of_marked_class_eq ρ σ hEq
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective c⁻¹
  let π : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' _
  have hAc : π A = c⁻¹ := hA
  change ρ.val.hom a = π (D l) at hρa
  change ρ.val.hom b = π B at hρb
  have hA₀ : (D m : PSL2) = (A * D l * A⁻¹ : SL(2, ℝ)) := by
    change (D m : PSL2) = π (A * D l * A⁻¹)
    rw [map_mul,map_mul,map_inv,hAc,inv_inv,← hσa,hc,hρa]
  have hA₁ : (C : PSL2) = (A * B * A⁻¹ : SL(2, ℝ)) := by
    change (C : PSL2) = π (A * B * A⁻¹)
    rw [map_mul,map_mul,map_inv,hAc,inv_inv,← hσb,hc,hρb]
  have hAOne := normalized_axial_pair_projective_conjugator_eq_one m l hm hl A C B hA₀ hA₁ hC hB
  have hOne : c = 1 := by
    have hInv : c⁻¹ = 1 := hAc.symm.trans hAOne
    simpa only [inv_inv,inv_one] using congrArg Inv.inv hInv
  apply Subtype.ext
  apply (show Function.Injective (fun r : Representation R => r.hom) from by
    rintro ⟨f⟩ ⟨g⟩ h
    exact congrArg Representation.mk h)
  ext w
  simp only [hc w,hOne,inv_one,one_mul,mul_one]

end WP.V5.Local.BorderedSource
