import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenAnchoredReferenceGraphFrames
import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceLabelledTree
import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceMixedFace
import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceMovingCuffLengthReadout
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology

/-! Actual joint external and internal lengths continue the same original
based mixed marking in its fixed zero-pattern topological family. -/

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

/-- On the original external face, the fully marked mixed class varies
continuously through the prescribed real based sewing, with literal boundary
and internal cuff lengths on the same marked holonomy. -/
theorem exists_open_actual_reference_moving_mixed_face_through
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
    {k n₀ : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n₀} {Z : Set (Fin n₀)}
    (L : X → LengthFace n₀ Z) (hL : Continuous L)
    (ι : Fin k → Fin r) (hι : Injective ι)
    (c : Vertex Γ₀.val (cut₀ ∘ ι)) (ρ₀ : BorderedWP.MarkedRepresentation P (L s).val)
    (hGroup : ρ₀.val.hom.range = Deck (componentSurface Γ₀.val (cut₀ ∘ ι) c))
    (hLabels : ∀ t i, 0 < (L s).val i → ∃ (j : Fin k) (d : Deck Γ₀.val),
      axisSet (ρ₀.val.hom (P.generator i)) ⊆
        (fun z : ℍ => (d : PSL2) • z) '' range (cut₀ (ι j)).axis ∧
      (L t).val i = ((x t).val (ι j) / (x s).val (ι j)) * (L s).val i)
    {m : ℕ} (internal : Fin m → Fin r) (cuffs : Fin m → Deck R.val)
    (hWord₀ : ∀ i, ∃ d : Deck Γ₀.val,
      let j := internal i
      let a := u (D.edgeVertex (j, 1)) * prescribedReferenceCuffDeck D (x s) Pᵥ (ρ s) j 1 *
        (u (D.edgeVertex (j, 1)))⁻¹
      ρ₀.val.hom (cuffs i) = (d : PSL2) * a * (d : PSL2)⁻¹ ∨
        ρ₀.val.hom (cuffs i) = (d : PSL2) * a⁻¹ * (d : PSL2)⁻¹) :
    ∃ (V : Set X) (hs : s ∈ V), IsOpen V ∧
      ∃ f : ∀ t : V, BorderedWP.MarkedRepresentation P (L t.val).val,
        Continuous (fun t => (Quot.mk _ ⟨(L t.val,(f t).val),(f t).property⟩ :
          TotalMarkedClass P Z)) ∧ (f ⟨s,hs⟩).val = ρ₀.val ∧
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
  obtain ⟨q,hRoot,hBaseQ,_,hPaths⟩ := exists_continuous_reference_length_placement_on_original_tree
    F hEval hF σ hσ T hT label hLabel root sV u huRoot hT₀
  have hu' : (fun v => q v sV) = u := funext hBaseQ
  have hDeck : Deck Γ₀.val = generated ((F sV).nativeAlgebra (fun v => q v sV)) := by
    rw [hBase,hu']
    exact hDeck₀
  have hAxis (i : Fin r) : range (cut₀ i).axis =
      (F sV).placedAxis (fun v => q v sV) (i, 1) := by
    rw [hBase,hu']
    exact hAxis₀ i
  have hPeripheral : ∀ j, (P₀.generator j : PSL2) =
      placedCuspDeck (ρ := ρ s) (fun v => q v sV) j := by
    rw [hu']
    exact hP₀
  have hZeros (t : V) (i : Fin n₀) : (L t.val).val i = 0 ↔ (L s).val i = 0 := by
    by_cases hi : i ∈ Z
    · rw [((L t.val).property i).1 hi,((L s).property i).1 hi]
    · exact iff_of_false (((L t.val).property i).2 hi).ne' (((L s).property i).2 hi).ne'
  obtain ⟨f,hf,hfBase,hEval',_⟩ := exists_actual_continuous_reference_mixed_chamber_varying_ends
    F hEval hF σ hσ q root hPaths stock hRoot hP sV Γ₀ cut₀ P₀ hDeck hSimple₀ hAxis hPeripheral
    (fun t => (L t.val).val) (fun t => (L t.val).nonnegative) hZeros ι hι c ρ₀ hGroup
    (fun t => hLabels t.val)
  have hTotal : Continuous (fun t => (Quot.mk _ ⟨(L t.val,(f t).val),(f t).property⟩ :
      TotalMarkedClass P Z)) :=
    continuous_quot_mk.comp (((hL.comp continuous_subtype_val).prodMk hf).subtype_mk _)
  refine ⟨V,hs,hV,f,hTotal,hfBase,fun t i => ?_⟩
  rw [hEval']
  obtain ⟨d,hd⟩ := hWord₀ i
  let d' := MulEquiv.subgroupCongr hDeck d
  have hCuff : (movingReferenceCuff F q sV (internal i)).val =
      u (D.edgeVertex (internal i, 1)) *
        prescribedReferenceCuffDeck D (x s) Pᵥ (ρ s) (internal i) 1 *
          (u (D.edgeVertex (internal i, 1)))⁻¹ := by
    change q _ sV * _ * (q _ sV)⁻¹ = _
    rw [hBaseQ]
  apply physicalLength_referenceLengthGraphBetween_of_cuff F hEval hF σ hσ q root hPaths sV t
    (internal i) _ d'
  rcases hd with hd | hd
  · left
    apply Subtype.ext
    change ρ₀.val.hom (cuffs i) =
      (d : PSL2) * (movingReferenceCuff F q sV (internal i)).val * _
    rw [hCuff]
    exact hd
  · right
    apply Subtype.ext
    change ρ₀.val.hom (cuffs i) =
      (d : PSL2) * (movingReferenceCuff F q sV (internal i)).val⁻¹ * _
    rw [hCuff]
    exact hd

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
