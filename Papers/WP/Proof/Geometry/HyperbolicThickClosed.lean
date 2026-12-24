import Papers.WP.Proof.Geometry.HyperbolicQuotientSurface

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ActualSurface

open PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- The original Thick predicate at an actual quotient point is exactly
the actual nontrivial SL deck-displacement bound at any chosen lift. -/
theorem thick_projection_iff (z : ℍ) :
    Thick (quotientSurface Γ hf) (OrbitSurface.projection Γ z) ↔
      ∀ γ : Γ, γ ≠ 1 → 2 * epsilon ≤ dist z ((γ : SL(2, ℝ)) • z) := by
  constructor
  · intro hz γ hγ
    apply hz z rfl (deckEquiv Γ γ)
    intro he
    apply hγ
    exact (deckEquiv Γ).injective (he.trans (deckEquiv Γ).map_one.symm)
  · intro hz w hw δ hδ
    obtain ⟨γ, rfl⟩ := (deckEquiv Γ).surjective δ
    have hγ : γ ≠ 1 := by
      intro he
      exact hδ ((congrArg (deckEquiv Γ) he).trans (deckEquiv Γ).map_one)
    have hw' : OrbitSurface.projection Γ z = OrbitSurface.projection Γ w := hw.symm
    obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hw'
    let η : Γ := b⁻¹ * γ * b
    have hη : η ≠ 1 := by
      intro he
      apply hγ
      have hconj := congrArg (fun a : Γ => b * a * b⁻¹) he
      dsimp [η] at hconj
      convert hconj using 1 <;> group
    have heq : dist w ((deckEquiv Γ γ).val w) = dist z ((η : SL(2, ℝ)) • z) := by
      change dist w ((γ : SL(2, ℝ)) • w) = _
      have hwb : w = (b : SL(2, ℝ)) • z := hb.symm
      rw [hwb]
      have ha : (γ : SL(2, ℝ)) • ((b : SL(2, ℝ)) • z) =
          (b : SL(2, ℝ)) • ((η : SL(2, ℝ)) • z) := by
        change (γ : SL(2, ℝ)) • ((b : SL(2, ℝ)) • z) =
          (b : SL(2, ℝ)) • (((b : SL(2, ℝ))⁻¹ * γ * b) • z)
        simp only [mul_smul, smul_inv_smul]
      rw [ha, (isometry_smul ℍ (b : SL(2, ℝ))).dist_eq]
    rw [heq]
    exact hz η hη

/-- The original thick set is closed in the original actual quotient
topology; all lift choices are eliminated by the proved displacement formula. -/
theorem isClosed_thick : IsClosed {p : OrbitSurface Γ | Thick (quotientSurface Γ hf) p} := by
  apply (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.isCoinducing.isClosed_preimage.mp
  have he : OrbitSurface.projection Γ ⁻¹' {p | Thick (quotientSurface Γ hf) p} =
      {z : ℍ | ∀ γ : Γ, γ ≠ 1 → 2 * epsilon ≤ dist z ((γ : SL(2, ℝ)) • z)} := by
    ext z
    exact thick_projection_iff Γ hf z
  rw [he]
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro γ
  apply isClosed_iInter
  intro hγ
  exact isClosed_le continuous_const (continuous_id.dist (isometry_smul ℍ (γ : SL(2, ℝ))).continuous)

end WP.Geometry.HyperbolicModel.ActualSurface
