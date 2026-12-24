import Papers.WP.Proof.Local.DisjointCarriers.ActualAnchoredReferenceAllPhaseGraph
import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceAnchoredMixedLengthSection
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology

/-! Continuous original mixed length coordinates on one local patch and the
full physical phase space, with its literal normalized starting parent. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreCover WP.V5.Local.BasedCarrier WP.V5.Local.BorderedSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen GraphSeam WP.RandomGeometry.PlanarCut
open WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel.Axial

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}

/-- The original retained mixed marked surface provides a continuous
local section through its actual normalized pants geometry. -/
theorem exists_open_actual_reference_mixed_length_section_all_phases_through
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hρ : ∀ c, Continuous fun t => (ρ t c).val)
    (s : X) (phase : Fin r → ℝ) (F₀ : ReferencePantsGraphFrames D (x s) Pᵥ (ρ s) phase)
    (hPrim₀ : ∀ i j, prescribedReferenceCuffDeck D (x s) Pᵥ (ρ s) i j ^ F₀.sign i j =
      physicalAxisTranslation (F₀.frame i j) ((x s).val i))
    (T : SimpleGraph (Fin D.components)) (hT : T.IsTree)
    (label : T.edgeSet → Fin r) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (root : Fin D.components) (u : Fin D.components → PSL2) (huRoot : u root = 1)
    (hu : ∀ e, u (D.edgeVertex (label e, 1)) * F₀.motion (label e) = u (D.edgeVertex (label e, 0)))
    (Γ₀ : CofiniteSurfaceGroup) (cut₀ : Fin r → PSLAxis Γ₀.val) (P₀ : PeripheralSystem Γ₀.val n)
    (hDeck₀ : Deck Γ₀.val = generated (F₀.nativeAlgebra u)) (hSimple₀ : IsSimpleCut Γ₀.val cut₀)
    (hAxis₀ : ∀ i, range (cut₀ i).axis = F₀.placedAxis u (i, 1))
    (hP₀ : ∀ j, (P₀.generator j : PSL2) = placedCuspDeck (ρ := ρ s) u j)
    {k n₀ : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n₀} {L : Fin n₀ → ℝ}
    (ι : Fin k → Fin r) (hι : Injective ι) (hFixed : ∀ t j, (x t).val (ι j) = (x s).val (ι j))
    (c : Vertex Γ₀.val (cut₀ ∘ ι)) (ρ₀ : BorderedWP.MarkedRepresentation P L)
    (hGroup : ρ₀.val.hom.range = Deck (componentSurface Γ₀.val (cut₀ ∘ ι) c))
    {m : ℕ} (internal : Fin m → Fin r) (cuffs : Fin m → Deck R.val)
    (hWord₀ : ∀ i, ∃ d : Deck Γ₀.val,
      let j := internal i
      let a := u (D.edgeVertex (j, 1)) * prescribedReferenceCuffDeck D (x s) Pᵥ (ρ s) j 1 *
        (u (D.edgeVertex (j, 1)))⁻¹
      ρ₀.val.hom (cuffs i) = (d : PSL2) * a * (d : PSL2)⁻¹ ∨
        ρ₀.val.hom (cuffs i) = (d : PSL2) * a⁻¹ * (d : PSL2)⁻¹) :
    ∃ (V : Set X) (hs : s ∈ V), IsOpen V ∧
      ∃ f : V × (Fin r → ℝ) → BorderedWP.MarkedRepresentation P L,
        Continuous (fun t => BorderedWP.toMarkedClass (f t)) ∧ (f (⟨s,hs⟩,phase)).val = ρ₀.val ∧
        ∀ t i, physicalLength ((f t).val.hom (cuffs i)) = (x t.1.val).val (internal i) := by
  obtain ⟨V,hs,F,hV,hBase,hF,hSign,hPrim⟩ :=
    exists_actual_open_reference_graph_all_phases_through hρ s phase F₀ hPrim₀
  let sV : V × (Fin r → ℝ) := (⟨s,hs⟩,phase)
  have hEval (v : Fin D.components) (a : Deck (Rᵥ v).val) :
      Continuous fun t : V × (Fin r → ℝ) => (ρ t.1.val v).val.hom a :=
    (continuous_representation_evaluation _ a).comp
      ((hρ v).comp (continuous_subtype_val.comp continuous_fst))
  let σ (e : Fin r × Fin 2) := F₀.sign e.1 e.2
  have hσ (t : V × (Fin r → ℝ)) (e : Fin r × Fin 2) : (F t).sign e.1 e.2 = σ e :=
    hSign t e.1 e.2
  have hT₀ (e : T.edgeSet) : u (D.edgeVertex (label e, 1)) * (F sV).motion (label e) =
      u (D.edgeVertex (label e, 0)) := by rw [hBase]; exact hu e
  have hDeck : Deck Γ₀.val = generated ((F sV).nativeAlgebra u) := by
    rw [hBase]
    exact hDeck₀
  have hAxis (i : Fin r) : range (cut₀ i).axis = (F sV).placedAxis u (i, 1) := by
    rw [hBase]
    exact hAxis₀ i
  refine ⟨V,hs,hV,?_⟩
  exact exists_actual_mixed_length_section_on_original_tree stock F hEval hF σ hσ hPrim sV
    T hT label hLabel root u huRoot hT₀ Γ₀ cut₀ P₀ hDeck hSimple₀ hAxis hP₀
    ι hι (fun t => hFixed t.1.val) c ρ₀ hGroup internal cuffs hWord₀

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
