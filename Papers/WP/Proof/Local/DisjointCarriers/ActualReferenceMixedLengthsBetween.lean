import Papers.WP.Proof.Local.DisjointCarriers.ActualConnectedReferenceCuffSigns
import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenReferencePantsGraphFrames
import Mathlib.Analysis.Convex.Topology
import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceAnchoredMixedLengthSection
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology

/-! Compare two arbitrary length parameters by the identical original
word graph, keeping the true reference marking and retained external ends. -/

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

/-- The full positive original internal length orthant is connected; fixed
external lengths can be appended to this single connected parameter space. -/
theorem positiveLengths_preconnected_space (r : ℕ) : PreconnectedSpace (PositiveLengths r) := by
  have hEq : {x : Fin r → ℝ | ∀ i, 0 < x i} = Set.univ.pi (fun _ : Fin r => Ioi (0 : ℝ)) := by
    ext x
    simp
  have hConv : Convex ℝ (Set.univ.pi (fun _ : Fin r => Ioi (0 : ℝ))) :=
    convex_pi (fun _ _ => convex_Ioi (0 : ℝ))
  have hC : IsPreconnected ({x : Fin r → ℝ | ∀ i, 0 < x i} : Set (Fin r → ℝ)) :=
    hEq.symm ▸ hConv.isPreconnected
  exact isPreconnected_iff_preconnectedSpace.mp hC

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ}

/-- The exact marked graph of the input surface realizes any other lengths
in the connected actual vertex family, preserving every original cuff word
and the fixed external boundary vector of its retained mixed chamber. -/
theorem exists_actual_reference_mixed_marked_lengths_between
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (hτ : Continuous τ)
    (s t : X) (F₀ : ReferencePantsGraphFrames D (x s) Pᵥ (ρ s) (τ s))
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
    (ι : Fin k → Fin r) (hι : Injective ι) (hFixed : ∀ j, (x t).val (ι j) = (x s).val (ι j))
    (c : Vertex Γ₀.val (cut₀ ∘ ι)) (ρ₀ : BorderedWP.MarkedRepresentation P L)
    (hGroup : ρ₀.val.hom.range = Deck (componentSurface Γ₀.val (cut₀ ∘ ι) c))
    {m : ℕ} (internal : Fin m → Fin r) (cuffs : Fin m → Deck R.val)
    (hWord₀ : ∀ i, ∃ d : Deck Γ₀.val,
      let j := internal i
      let a := u (D.edgeVertex (j, 1)) * prescribedReferenceCuffDeck D (x s) Pᵥ (ρ s) j 1 *
        (u (D.edgeVertex (j, 1)))⁻¹
      ρ₀.val.hom (cuffs i) = (d : PSL2) * a * (d : PSL2)⁻¹ ∨
        ρ₀.val.hom (cuffs i) = (d : PSL2) * a⁻¹ * (d : PSL2)⁻¹) :
    ∃ f : BorderedWP.MarkedRepresentation P L,
      ∀ i, physicalLength (f.val.hom (cuffs i)) = (x t).val (internal i) := by
  obtain ⟨U,G,σ,_,ht,_,_,hSignG,hPrimG⟩ :=
    exists_actual_open_reference_pants_graph_frames hρ τ hτ t
  let F₁ := G ⟨t,ht⟩
  have hPrim₁ (i j) : prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ F₁.sign i j =
      physicalAxisTranslation (F₁.frame i j) ((x t).val i) := by
    rw [show F₁.sign i j = σ (i,j) from hSignG ⟨t,ht⟩ i j]
    exact hPrimG ⟨t,ht⟩ i j
  have hConst (i : Fin r) (j : Fin 2) : F₁.sign i j = F₀.sign i j := by
    let v := D.edgeVertex (i,j)
    let w := prescribedCuffSlot D i j
    let ℓ (p : X) := D.boundaryLengths (x p).val v
    have hL (p : X) : 0 < ℓ p w := by
      change 0 < D.boundaryLengths (x p).val (D.edgeVertex (i,j)) (prescribedCuffSlot D i j)
      rw [prescribedCuffSlot_length]
      exact (x p).property i
    have hRead (p : X) : ℓ p w = (x p).val i := prescribedCuffSlot_length D (x p) i j
    have h₀ : ((ρ s v).val.hom ((Pᵥ v).generator w)) ^ F₀.sign i j =
        physicalAxisTranslation (F₀.frame i j) (ℓ s w) := by rw [hRead]; exact hPrim₀ i j
    have h₁ : ((ρ t v).val.hom ((Pᵥ v).generator w)) ^ F₁.sign i j =
        physicalAxisTranslation (F₁.frame i j) (ℓ t w) := by rw [hRead]; exact hPrim₁ i j
    obtain ⟨Q,hQin,hQ⟩ := exists_inward_peripheral_frame_with_base_sign_of_preconnected
      ℓ (fun p => ρ p v) (hρ v) w hL s (F₀.frame i j) (F₀.sign i j) (F₀.sign_valid i j)
      h₀ (F₀.inward i j) t
    exact actual_marked_peripheral_inward_sign_unique (ρ t v) w (hL t) (F₁.frame i j) Q
      (F₁.sign i j) (F₀.sign i j) (F₁.sign_valid i j) (F₀.sign_valid i j)
      h₁ hQ (F₁.inward i j) hQin
  let _ : TopologicalSpace Bool := ⊥
  let _ : DiscreteTopology Bool := ⟨rfl⟩
  let p : Bool → X := fun b => if b then t else s
  let F : ∀ b : Bool, ReferencePantsGraphFrames D (x (p b)) Pᵥ (ρ (p b)) (τ (p b)) := by
    intro b
    cases b
    · exact F₀
    · exact F₁
  have hEval (v : Fin D.components) (w : Deck (Rᵥ v).val) :
      Continuous fun b : Bool => (ρ (p b) v).val.hom w := continuous_of_discreteTopology
  have hMotion (i : Fin r) : Continuous fun b => (F b).motion i := continuous_of_discreteTopology
  let η (e : Fin r × Fin 2) := F₀.sign e.1 e.2
  have hSig (b : Bool) (e : Fin r × Fin 2) : (F b).sign e.1 e.2 = η e := by
    cases b
    · rfl
    · exact hConst e.1 e.2
  have hFrame (b : Bool) (i : Fin r) (j : Fin 2) :
      prescribedReferenceCuffDeck D (x (p b)) Pᵥ (ρ (p b)) i j ^ (F b).sign i j =
        physicalAxisTranslation ((F b).frame i j) ((x (p b)).val i) := by
    cases b
    · exact hPrim₀ i j
    · exact hPrim₁ i j
  have hFix (b : Bool) (j : Fin k) : (x (p b)).val (ι j) = (x (p false)).val (ι j) := by
    cases b
    · rfl
    · exact hFixed j
  obtain ⟨f,_,_,hLengths⟩ := exists_actual_mixed_length_section_on_original_tree
    stock F hEval hMotion η hSig hFrame false T hT label hLabel root u huRoot hu
    Γ₀ cut₀ P₀ hDeck₀ hSimple₀ hAxis₀ hP₀ ι hι hFix c ρ₀ hGroup internal cuffs hWord₀
  exact ⟨f true,hLengths true⟩

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
