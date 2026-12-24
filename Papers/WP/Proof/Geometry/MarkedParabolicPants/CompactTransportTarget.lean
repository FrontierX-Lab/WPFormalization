import Papers.WP.Proof.Geometry.MarkedParabolicPants.RepresentationDefinitions
import Papers.WP.Proof.Geometry.ParabolicClosedHeight

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.MarkedPantsFamilyProposal
open _root_.Topology Set WP.V5.Local WP.Geometry.HyperbolicCusps

/-- A real compact period-one rectangle in ONE supplied actual cusp frame. -/
def framedCompactBand (P : SL(2,ℝ)) (a b : ℝ) : Set ℍ :=
  (fun (p : ℝ × ℝ) => P • horizontalCoordinates.symm p) '' (Icc 0 1 ×ˢ Icc a b)

/-- A smaller TYPE-ONLY normal geometric candidate. It asks for actual
local quotient charts on a given compact carrier, not a global H²
trivialization or whole-core image. No operator or estimate is a field. -/
def CompactMarkedParabolicPantsTransport : Prop :=
  ∀ (I : Set ℝ), IsOpen I →
  ∀ (X Y P Q : ℝ → SL(2,ℝ)),
    (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun s => X s i j) I) →
    (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun s => Y s i j) I) →
    (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun s => P s i j) I) →
    (∀ i j : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun s => Q s i j) I) →
    (∀ s ∈ I, WP.Geometry.HyperbolicMargulis.inFrame (P s) (X s)=
      WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent 1) →
    (∀ s ∈ I, WP.Geometry.HyperbolicMargulis.inFrame (Q s) (Y s)=
      WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent 1) →
    (∀ s ∈ I, Matrix.trace ((X s)*(Y s)).val < -2) →
    (∀ s ∈ I, Function.Injective (pairRepresentation (X s) (Y s))) →
    (∀ s ∈ I, DiscreteTopology (pairRepresentation (X s) (Y s)).range) →
    (∀ s ∈ I, IsCancelSMul (pairRepresentation (X s) (Y s)).range ℍ) →
    ∀ s₀ ∈ I, ∀ (K K₀ : Set ℍ), IsCompact K → IsCompact K₀ →
      K₀ ⊆ interior (CoreCover.coreDomain (pairEffectiveGroup (X s₀) (Y s₀))) →
    ∀ a b : ℝ, cuspCutHeight 1 (1/4)<a → a<b →
      ∃ (r : ℝ) (U : Set ℍ) (φ ψ : ℝ → ℍ → ℍ),
        0<r ∧ Ioo (s₀-r) (s₀+r) ⊆ I ∧ IsOpen U ∧
        K ∪ K₀ ∪ framedCompactBand (P s₀) a b ⊆ U ∧
        (∀ g : FreeGroup Bool, ∀ z∈U,
          pairRepresentation (X s₀) (Y s₀) g • z∈U) ∧
        (∀ z∈U, φ s₀ z=z) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun (p : ℝ × ℂ) => planeExpression (φ p.1) p.2)
          (Ioo (s₀-r) (s₀+r) ×ˢ ((↑) '' U : Set ℂ)) ∧
        IsOpen {p : ℝ × ℂ | p.1∈Ioo (s₀-r) (s₀+r) ∧
          ∃ z∈U, (φ p.1 z : ℂ)=p.2} ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun (p : ℝ × ℂ) => planeExpression (ψ p.1) p.2)
          {p : ℝ × ℂ | p.1∈Ioo (s₀-r) (s₀+r) ∧ ∃ z∈U, (φ p.1 z : ℂ)=p.2} ∧
        (∀ s∈Ioo (s₀-r) (s₀+r),
          IsOpenEmbedding (fun z : U => φ s z.val) ∧
          (∀ z∈U, ψ s (φ s z)=z) ∧
          (∀ z∈φ s '' U, ψ s z∈U ∧ φ s (ψ s z)=z) ∧
          (∀ g : FreeGroup Bool, ∀ z∈U,
            φ s (pairRepresentation (X s₀) (Y s₀) g • z)=
              pairRepresentation (X s) (Y s) g • φ s z) ∧
          φ s '' K₀ ⊆ interior (CoreCover.coreDomain (pairEffectiveGroup (X s) (Y s))) ∧
          (∀ x∈Icc (0:ℝ) 1, ∀ h∈Icc a b,
            φ s (P s₀ • horizontalCoordinates.symm (x,h))=
              P s • horizontalCoordinates.symm (x,h)))

end WP.V5.Stage1.MarkedPantsFamilyProposal
