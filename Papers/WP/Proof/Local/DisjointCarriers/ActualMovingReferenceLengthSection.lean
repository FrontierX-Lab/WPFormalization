import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceMixedSlice
import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceMovingCuffLengthReadout

/-! The continuous original mixed holonomy records the exact physical
length of every based original cuff word of the same chosen marking. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.BoundaryRelabelProposal GraphSeam
open WP.Geometry.HyperbolicModel.Axial

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ} (F : ∀ t, ReferencePantsGraphFrames D (x t) Pᵥ (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (Rᵥ c).val), Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2)) (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (continuousReferenceLengthAlgebra F hρ hF σ hσ q) a b, w.eval = 1)

local notation "Q[" t "]" => (fun c => q c t)
local notation "J[" t "]" => (F t).nativeAlgebra Q[t]
local notation "E[" s ";" t "]" => referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t

include hPaths in
/-- The same fixed marked mixed deck provides a local length section
once the based cuff words are read at the actual original sewing. -/
theorem exists_actual_moving_reference_mixed_length_section
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hRoot : q root = 1)
    (hFrame : ∀ t i j, prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (s : X) (Γ₀ : CofiniteSurfaceGroup) (cut₀ : Fin r → PSLAxis Γ₀.val)
    (P₀ : PeripheralSystem Γ₀.val n)
    (hDeck₀ : Deck Γ₀.val = generated J[s]) (hSimple₀ : IsSimpleCut Γ₀.val cut₀)
    (hAxis₀ : ∀ i, range (cut₀ i).axis = (F s).placedAxis Q[s] (i, 1))
    (hP₀ : ∀ j, (P₀.generator j : PSL2) = placedCuspDeck (ρ := ρ s) Q[s] j)
    {k n₀ : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n₀} {L : Fin n₀ → ℝ}
    (ι : Fin k → Fin r) (hι : Injective ι) (hFixed : ∀ t j, (x t).val (ι j) = (x s).val (ι j))
    (c : Vertex Γ₀.val (cut₀ ∘ ι)) (ρ₀ : BorderedWP.MarkedRepresentation P L)
    (hGroup : ρ₀.val.hom.range = Deck (componentSurface Γ₀.val (cut₀ ∘ ι) c))
    {m : ℕ} (internal : Fin m → Fin r) (cuffs : Fin m → Deck R.val)
    (hWord : ∀ i, ∃ d : generated J[s],
      let a := MulEquiv.subgroupCongr hDeck₀
        (actualCoarseChamberDeckEmbedding (cut₀ ∘ ι) c ρ₀ hGroup (cuffs i))
      a = d * movingReferenceCuff F q s (internal i) * d⁻¹ ∨
        a = d * (movingReferenceCuff F q s (internal i))⁻¹ * d⁻¹) :
    ∃ f : X → BorderedWP.MarkedRepresentation P L,
      Continuous (fun t => BorderedWP.toMarkedClass (f t)) ∧ (f s).val = ρ₀.val ∧
      ∀ t i, physicalLength ((f t).val.hom (cuffs i)) = (x t).val (internal i) := by
  obtain ⟨f,hf,hBase,hExact,_⟩ := exists_actual_continuous_reference_mixed_chamber
    F hρ hF σ hσ q root hPaths stock hRoot hFrame s Γ₀ cut₀ P₀ hDeck₀ hSimple₀ hAxis₀ hP₀
    ι hι hFixed c ρ₀ hGroup
  refine ⟨f,continuous_quot_mk.comp (hf.subtype_mk _),hBase,fun t i => ?_⟩
  rw [hExact]
  obtain ⟨d,hd⟩ := hWord i
  exact physicalLength_referenceLengthGraphBetween_of_cuff F hρ hF σ hσ q root hPaths s t
    (internal i) _ d hd

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
