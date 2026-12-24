import Papers.WP.Proof.Geometry.ActualAnyCuspSimpleSeed
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalBoundedPantsIteration

/-! The normalized first-contact short cuff initiates the quantitative
pants cut on the original arbitrary cusped finite-area surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open CompleteFiniteType PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicCollar WP.V5.Local.Statements

/-- Every original complete finite-area surface with an actual cusp has
a full simple geodesic cut with a bound depending on total area and rank. -/
theorem exists_actual_original_cusped_bounded_pants_cut
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {n : ℕ} (hf : OrbitSurface.area Γ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Γ)
    (c : ParabolicCuspClass Γ) :
    let r := pantsDimension (completeBorderedGeometry Γ hf).genus n
    let A := (OrbitSurface.area Γ univ).toReal
    ∃ F : Finset (Classes.Primitive Γ), F.card = r ∧
      (∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
        (Ico 0 (Classes.length Γ c))) ∧
      (∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) ∧
      ∀ c ∈ F, Classes.length Γ c ≤ (8 : ℝ)^r * (A + max 0 (2 * (A + 1))) := by
  intro r A
  apply exists_actual_original_bounded_pants_cut_of_seed Γ hf β
  intro hRank
  apply exists_actual_cusped_simple_pants_seed Γ hf c
  change 0 < pantsDimension (completeBorderedGeometry Γ hf).genus
    (Nat.card (ParabolicCuspClass Γ))
  rw [(Nat.card_congr β).symm,Nat.card_fin]
  exact hRank

end WP.Geometry.HyperbolicModel.FiniteCut
