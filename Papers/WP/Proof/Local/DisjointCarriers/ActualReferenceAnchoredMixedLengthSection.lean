import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenAnchoredReferenceGraphFrames
import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceLabelledTree
import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceLengthSection
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology

/-! Continuous local mixed length coordinates in the exact gauge of the
original inverse sewing, with no choice of a different reference marking. -/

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
  {τ : X → Fin r → ℝ}

/-- Retain the precise based reference words from the original tree at
its prescribed initial placement while the actual framed graph moves. -/
theorem exists_actual_mixed_length_section_on_original_tree
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (F : ∀ t, ReferencePantsGraphFrames D (x t) Pᵥ (ρ t) (τ t))
    (hρ : ∀ c (a : Deck (Rᵥ c).val), Continuous fun t => (ρ t c).val.hom a)
    (hF : ∀ e, Continuous fun t => (F t).motion e)
    (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
    (hFrame : ∀ t i j, prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (s : X)
    (T : SimpleGraph (Fin D.components)) (hT : T.IsTree)
    (label : T.edgeSet → Fin r) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (root : Fin D.components) (u : Fin D.components → PSL2) (huRoot : u root = 1)
    (hu : ∀ e, u (D.edgeVertex (label e, 1)) * (F s).motion (label e) =
      u (D.edgeVertex (label e, 0)))
    (Γ₀ : CofiniteSurfaceGroup) (cut₀ : Fin r → PSLAxis Γ₀.val) (P₀ : PeripheralSystem Γ₀.val n)
    (hDeck₀ : Deck Γ₀.val = generated ((F s).nativeAlgebra u)) (hSimple₀ : IsSimpleCut Γ₀.val cut₀)
    (hAxis₀ : ∀ i, range (cut₀ i).axis = (F s).placedAxis u (i, 1))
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
    ∃ f : X → BorderedWP.MarkedRepresentation P L,
      Continuous (fun t => BorderedWP.toMarkedClass (f t)) ∧ (f s).val = ρ₀.val ∧
      ∀ t i, physicalLength ((f t).val.hom (cuffs i)) = (x t).val (internal i) := by
  obtain ⟨q,hRoot,hBase,_,hPaths⟩ := exists_continuous_reference_length_placement_on_original_tree
    F hρ hF σ hσ T hT label hLabel root s u huRoot hu
  have hu' : (fun v => q v s) = u := funext hBase
  have hDeck : Deck Γ₀.val = generated ((F s).nativeAlgebra (fun v => q v s)) := by
    rw [hu']
    exact hDeck₀
  have hAxis : ∀ i, range (cut₀ i).axis = (F s).placedAxis (fun v => q v s) (i, 1) := by
    rw [hu']
    exact hAxis₀
  have hPeripheral : ∀ j, (P₀.generator j : PSL2) =
      placedCuspDeck (ρ := ρ s) (fun v => q v s) j := by
    rw [hu']
    exact hP₀
  have hWord (i : Fin m) : ∃ d : generated ((F s).nativeAlgebra (fun v => q v s)),
      let a := MulEquiv.subgroupCongr hDeck
        (actualCoarseChamberDeckEmbedding (cut₀ ∘ ι) c ρ₀ hGroup (cuffs i))
      a = d * movingReferenceCuff F q s (internal i) * d⁻¹ ∨
        a = d * (movingReferenceCuff F q s (internal i))⁻¹ * d⁻¹ := by
    obtain ⟨d,hd⟩ := hWord₀ i
    have hCuff : (movingReferenceCuff F q s (internal i)).val =
        u (D.edgeVertex (internal i, 1)) *
          prescribedReferenceCuffDeck D (x s) Pᵥ (ρ s) (internal i) 1 *
            (u (D.edgeVertex (internal i, 1)))⁻¹ := by
      change q _ s * _ * (q _ s)⁻¹ = _
      rw [hBase]
    refine ⟨MulEquiv.subgroupCongr hDeck d,?_⟩
    rcases hd with hd | hd
    · left
      apply Subtype.ext
      change ρ₀.val.hom (cuffs i) =
        (d : PSL2) * (movingReferenceCuff F q s (internal i)).val * _
      rw [hCuff]
      exact hd
    · right
      apply Subtype.ext
      change ρ₀.val.hom (cuffs i) =
        (d : PSL2) * (movingReferenceCuff F q s (internal i)).val⁻¹ * _
      rw [hCuff]
      exact hd
  exact exists_actual_moving_reference_mixed_length_section
    F hρ hF σ hσ q root hPaths stock hRoot hFrame s Γ₀ cut₀ P₀ hDeck hSimple₀
    hAxis hPeripheral ι hι hFixed c ρ₀ hGroup internal cuffs hWord

/-- The original retained mixed marked surface provides a continuous
local section through its actual normalized pants geometry. -/
theorem exists_open_actual_reference_mixed_length_section_through
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (hτ : Continuous τ)
    (s : X) (F₀ : ReferencePantsGraphFrames D (x s) Pᵥ (ρ s) (τ s))
    (hPrim₀ : ∀ i j, prescribedReferenceCuffDeck D (x s) Pᵥ (ρ s) i j ^ F₀.sign i j =
      physicalAxisTranslation (F₀.frame i j) ((x s).val i))
    (hMotion₀ : ∀ i, F₀.motion i = oppositeSewingMotion (F₀.frame i 0) (F₀.frame i 1) (τ s i))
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
      ∃ f : V → BorderedWP.MarkedRepresentation P L,
        Continuous (fun t => BorderedWP.toMarkedClass (f t)) ∧ (f ⟨s,hs⟩).val = ρ₀.val ∧
        ∀ t i, physicalLength ((f t).val.hom (cuffs i)) = (x t.val).val (internal i) := by
  obtain ⟨V,hs,F,hV,_,hF,hBase,hSign,hPrim⟩ :=
    exists_actual_open_reference_pants_graph_frames_exact_base hρ τ hτ s F₀ hPrim₀ hMotion₀
  let sV : V := ⟨s,hs⟩
  have hEval (v : Fin D.components) (a : Deck (Rᵥ v).val) :
      Continuous fun t : V => (ρ t.val v).val.hom a :=
    (continuous_representation_evaluation _ a).comp ((hρ v).comp continuous_subtype_val)
  let σ (e : Fin r × Fin 2) := F₀.sign e.1 e.2
  have hσ (t : V) (e : Fin r × Fin 2) : (F t).sign e.1 e.2 = σ e := hSign t e.1 e.2
  have hP (t : V) (i : Fin r) (j : Fin 2) :
      prescribedReferenceCuffDeck D (x t.val) Pᵥ (ρ t.val) i j ^ (F t).sign i j =
        physicalAxisTranslation ((F t).frame i j) ((x t.val).val i) := by
    rw [hSign]
    exact hPrim t i j
  have hT₀ (e : T.edgeSet) : u (D.edgeVertex (label e, 1)) * (F sV).motion (label e) =
      u (D.edgeVertex (label e, 0)) := by rw [hBase]; exact hu e
  have hDeck : Deck Γ₀.val = generated ((F sV).nativeAlgebra u) := by
    rw [hBase]
    exact hDeck₀
  have hAxis (i : Fin r) : range (cut₀ i).axis = (F sV).placedAxis u (i, 1) := by
    rw [hBase]
    exact hAxis₀ i
  refine ⟨V,hs,hV,?_⟩
  exact exists_actual_mixed_length_section_on_original_tree stock F hEval hF σ hσ hP sV
    T hT label hLabel root u huRoot hT₀ Γ₀ cut₀ P₀ hDeck hSimple₀ hAxis hP₀
    ι hι (fun t => hFixed t.val) c ρ₀ hGroup internal cuffs hWord₀

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
