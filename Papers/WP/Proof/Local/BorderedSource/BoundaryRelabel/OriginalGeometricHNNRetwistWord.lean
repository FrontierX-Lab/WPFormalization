import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCofiniteChamberMixedRetention
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness

/-! A literal loop transition in the original parent gives the exact
marked HNN time after putting the original incident chamber back at its base. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (rho : BorderedWP.MarkedRepresentation P L)
  {a : PSLAxis R.val} {D : CutSides a} (S : NonseparatingSides D)
  {Γ Λ : SurfaceGroup} (f : Deck R.val →* Deck Γ) (E : Deck Γ ≃* Deck Λ)
  (hBase : ∀ d, (f d : PSL2) = rho.val.hom d)

local notation "raw" => (⟨(Deck Λ).subtype.comp (E.toMonoidHom.comp f)⟩ : Representation R)

include hBase in
private theorem original_postconjugated_HNN_values
    (K : Subgroup (Deck Γ)) (k seam : Deck Γ) (θ : PSL2)
    (hFix : ∀ d : K, (E d.val : PSL2) = (d.val : PSL2))
    (hStep : (E seam : PSL2) = θ * (seam : PSL2))
    (hSide : ∀ v : componentStabilizer a D.left, k⁻¹ * f v.val * k ∈ K)
    (tau : BorderedWP.MarkedRepresentation P L)
    (hTau : ∀ d, tau.val.hom d = ((k : PSL2)*(E k : PSL2)⁻¹) *
      (raw).hom d * ((k : PSL2)*(E k : PSL2)⁻¹)⁻¹) :
    (∀ v : componentStabilizer a D.left, tau.val.hom v.val = rho.val.hom v.val) ∧
      (((∃ d : K, k⁻¹ * f S.stableLetter * k = seam * d.val) →
        tau.val.hom S.stableLetter =
          ((k : PSL2) * θ * (k : PSL2)⁻¹) * rho.val.hom S.stableLetter) ∧
      ((∃ d : K, k⁻¹ * f S.stableLetter * k = seam⁻¹ * d.val) →
        tau.val.hom S.stableLetter =
          ((k : PSL2) * (seam : PSL2)⁻¹ * θ⁻¹ * (seam : PSL2) * (k : PSL2)⁻¹) * rho.val.hom S.stableLetter)) := by
  have hEval (d : Deck R.val) :
      tau.val.hom d = (k : PSL2) * (E (k⁻¹ * f d * k) : PSL2) * (k : PSL2)⁻¹ := by
    rw [hTau]
    change ((k : PSL2)*(E k : PSL2)⁻¹) * (E (f d) : PSL2) * ((k : PSL2)*(E k : PSL2)⁻¹)⁻¹ = _
    simp only [map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hEval₀ (d : Deck R.val) :
      rho.val.hom d = (k : PSL2) * (↑(k⁻¹ * f d * k) : PSL2) * (k : PSL2)⁻¹ := by
    rw [←hBase]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    group
  refine ⟨fun v => ?_,fun pos => ?_,fun neg => ?_⟩
  · rw [hEval,hEval₀,hFix ⟨_,hSide v⟩]
  · obtain ⟨d,hd⟩ := pos
    rw [hEval,hEval₀,hd,map_mul,Subgroup.coe_mul,hStep]
    have he := hFix d
    change (k : PSL2) * (θ * (seam : PSL2) * (E d.val : PSL2)) * (k : PSL2)⁻¹ = _
    simp only [he,Subgroup.coe_mul]
    group
  · obtain ⟨d,hd⟩ := neg
    rw [hEval,hEval₀,hd,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv,hStep]
    have he := hFix d
    change (k : PSL2) * ((θ * (seam : PSL2))⁻¹ * (E d.val : PSL2)) * (k : PSL2)⁻¹ = _
    simp only [he,Subgroup.coe_mul,Subgroup.coe_inv]
    group

include hBase in
/-- The exact graph retwist satisfies the original marked HNN relation
once the actual stable word and its signed physical frame are read out. -/
theorem original_geometric_retwist_is_HNN_of_native_stable_word
    (K : Subgroup (Deck Γ)) (k seam : Deck Γ) (θ : PSL2)
    (hFix : ∀ d : K, (E d.val : PSL2) = (d.val : PSL2))
    (hStep : (E seam : PSL2) = θ * (seam : PSL2))
    (hSide : ∀ v : componentStabilizer a D.left, k⁻¹ * f v.val * k ∈ K)
    (hMixed : BorderedWP.MixedAdmissible P L raw)
    (Q : SL(2,ℝ)) (t : ℝ) (hNorm : NormalizesImageAxis rho.val a.deck Q)
    (hLetter :
      ((∃ d : K, k⁻¹ * f S.stableLetter * k = seam * d.val) ∧
        (k : PSL2) * θ * (k : PSL2)⁻¹ = physicalAxisTranslation Q t) ∨
      ((∃ d : K, k⁻¹ * f S.stableLetter * k = seam⁻¹ * d.val) ∧
        (k : PSL2) * (seam : PSL2)⁻¹ * θ⁻¹ * (seam : PSL2) * (k : PSL2)⁻¹ =
          physicalAxisTranslation Q t)) :
    ∃ tau : BorderedWP.MarkedRepresentation P L, NonseparatingTwistRelation S rho.val tau.val Q t := by
  let h := (k : PSL2) * (E k : PSL2)⁻¹
  obtain ⟨tau,_,hTau⟩ :=
    original_bordered_postconjugated_representative (⟨raw,hMixed⟩ : BorderedWP.MarkedRepresentation P L) h
  obtain ⟨hV,hP,hN⟩ := original_postconjugated_HNN_values rho S f E hBase K k seam θ
    hFix hStep hSide tau hTau
  refine ⟨tau,hNorm,hV,?_⟩
  rcases hLetter with ⟨hp,he⟩ | ⟨hn,he⟩
  · exact (hP hp).trans (by rw [he])
  · exact (hN hn).trans (by rw [he])

#print axioms original_geometric_retwist_is_HNN_of_native_stable_word

end WP.V5.BoundaryRelabelProposal
