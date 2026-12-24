import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceMovingAmbientMarking
import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenReferencePantsGraphFrames
import Papers.WP.Proof.Local.DisjointCarriers.ContinuousReferencePantsPieces
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology

/-! A continuous family of actual prescribed pieces gives a local family
of original fully marked cofinite representations with the literal cuts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.Axial GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ}

section StartingPoint

variable (F : ∀ t, ReferencePantsGraphFrames D (x t) Pᵥ (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (Rᵥ c).val),
    Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2)) (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (continuousReferenceLengthAlgebra F hρ hF σ hσ q) a b, w.eval = 1)

local notation "qAt[" t "]" => (fun c => q c t)
local notation "DeckAt[" t "]" => generated ((F t).nativeAlgebra qAt[t])

include hPaths in
/-- Start the marked graph at its own literal reference group, keeping
both its actual peripheral words and all prescribed cutting lengths. -/
theorem exists_actual_self_marked_reference_moving_cofinite_graph
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hRoot : q root = 1)
    (hFrame : ∀ t i j, prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (s : X) :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n) (f : X → FN.MarkedRepresentation P),
      Continuous f ∧ (∀ a : Deck R.val, (f s).val.hom a = a.val) ∧
        ∀ t, ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val)
          (C : Fin D.components → Vertex Γ.val cut) (P' : PeripheralSystem Γ.val n),
          (f t).val.hom.range = Deck Γ.val ∧ IsSimpleCut Γ.val cut ∧
          (∀ e, (cut e).period = (x t).val e ∧ range (cut e).axis = (F t).placedAxis qAt[t] (e,1)) ∧
          (∀ c, componentRegion Γ.val cut (C c) = placedInterior (ρ := ρ t) qAt[t] c ∧
            Deck (componentSurface Γ.val cut (C c)) = ((F t).nativeAlgebra qAt[t]).group c) ∧
          ∀ j, (P'.generator j : PSL2) = placedCuspDeck (ρ := ρ t) qAt[t] j := by
  have hPath (t : X) := continuous_reference_length_identity_paths F hρ hF σ hσ q hPaths t
  have hR (t : X) : q root t = 1 := congrArg (fun z : C(X, PSL2) => z t) hRoot
  obtain ⟨R,_,hDeck,_,_,_,_,_,P,_,hP⟩ :=
    (F s).actual_cofinite_parent_marked_geometry qAt[s] (actual_childCuffAtlas (ρ := ρ s))
      root (hR s) (hPath s)
  let e : Deck R.val ≃* DeckAt[s] := MulEquiv.subgroupCongr hDeck
  have hCusp (j : Fin n) : ∃ b : DeckAt[s],
      e (P.generator j) = b * movingPlacedCusp F q s j * b⁻¹ ∨
      e (P.generator j) = b * (movingPlacedCusp F q s j)⁻¹ * b⁻¹ := by
    have h : e (P.generator j) = movingPlacedCusp F q s j := Subtype.ext (hP j)
    exact ⟨1,Or.inl (by simpa only [one_mul,inv_one,mul_one] using h)⟩
  obtain ⟨f,hf,hfRaw⟩ := exists_actual_prescribed_marked_moving_cofinite_graph
    F hρ hF σ hσ q root hPaths stock hRoot hFrame R P s e (Homeomorph.refl ℍ)
    isotopicToIdentity_refl (fun _ _ => rfl) hCusp
  refine ⟨R,P,f,hf,?_,?_⟩
  · intro a
    rw [hfRaw s]
    let E := continuousReferenceLengthEquiv F hρ hF σ hσ q root hPaths s
    change (E (E.symm (e a))).val = a.val
    rw [MulEquiv.apply_symm_apply]
    rfl
  · intro t
    obtain ⟨Γ,cut,hDeck',_,_,hSimple,hCut,C,P',hC,hP'⟩ :=
      (F t).actual_cofinite_parent_marked_geometry qAt[t] (actual_childCuffAtlas (ρ := ρ t))
        root (hR t) (hPath t)
    have hRange := (continuous_reference_length_representation_exact_range F hρ hF σ hσ q
      R root hPaths s e t).2
    refine ⟨Γ,cut,C,P',?_,hSimple,fun i => ⟨(hCut i).1,(hCut i).2.1⟩,
      fun c => ⟨(hC c).1,(hC c).2.2⟩,hP'⟩
    rw [hfRaw t,hRange,hDeck']

end StartingPoint

/-- A common continuous frame neighborhood and one labelled spanning
tree furnish a moving actual marked source from continuous true pieces. -/
theorem exists_open_actual_reference_marked_moving_cofinite_source
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (hτ : Continuous τ)
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components) (s : X) :
    ∃ (V : Set X) (hs : s ∈ V), IsOpen V ∧
      ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n)
        (f : V → FN.MarkedRepresentation P),
        Continuous f ∧ (∀ a : Deck R.val, (f ⟨s,hs⟩).val.hom a = a.val) ∧
          ∀ t : V, ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val),
            (f t).val.hom.range = Deck Γ.val ∧ IsSimpleCut Γ.val cut ∧
            ∀ i, (cut i).period = (x t.val).val i := by
  obtain ⟨V,F,σ,hV,hs,_hFrames,hF,hσ,hFrame⟩ :=
    exists_actual_open_reference_pants_graph_frames hρ τ hτ s
  have hEval (c : Fin D.components)
      (a : Deck (Rᵥ c).val) :
      Continuous (fun t : V => (ρ t.val c).val.hom a) :=
    (continuous_representation_evaluation _ a).comp ((hρ c).comp continuous_subtype_val)
  let hσ' (t : V) (e : Fin r × Fin 2) := hσ t e.1 e.2
  obtain ⟨q,_,_,_,_,hRoot,_,_,hPaths⟩ :=
    exists_continuous_reference_length_placement F hEval hF σ hσ' hConn root
  have hFrame' (t : V) (i : Fin r) (j : Fin 2) :
      prescribedReferenceCuffDeck D (x t.val) Pᵥ (ρ t.val) i j ^ (F t).sign i j =
        physicalAxisTranslation ((F t).frame i j) ((x t.val).val i) := by
    rw [hσ t i j]
    exact hFrame t i j
  obtain ⟨R,P,f,hf,hBase,hGeom⟩ :=
    exists_actual_self_marked_reference_moving_cofinite_graph F hEval hF σ hσ' q root hPaths stock
      hRoot hFrame' (⟨s,hs⟩ : V)
  refine ⟨V,hs,hV,R,P,f,hf,hBase,fun t => ?_⟩
  obtain ⟨Γ,cut,_,_,hRange,hSimple,hCut,_,_⟩ := hGeom t
  exact ⟨Γ,cut,hRange,hSimple,fun i => (hCut i).1⟩

/-- The original trinion stock on the named vertices gives a continuous
local family of fully marked cofinite parents for any varying lengths
and physical phases. Every named waist retains its prescribed period. -/
theorem exists_open_actual_reference_marked_moving_cofinite_source_of_trinions
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hg : ∀ c, D.genus c = 0) (hn : ∀ c, D.boundaryCount c = 3)
    (hx : Continuous x) (hτ : Continuous τ)
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components) (s : X) :
    ∃ (V : Set X) (hs : s ∈ V), IsOpen V ∧
      ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n)
        (f : V → FN.MarkedRepresentation P),
        Continuous f ∧ (∀ a : Deck R.val, (f ⟨s,hs⟩).val.hom a = a.val) ∧
          ∀ t : V, ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val),
            (f t).val.hom.range = Deck Γ.val ∧ IsSimpleCut Γ.val cut ∧
            ∀ i, (cut i).period = (x t.val).val i := by
  obtain ⟨pieces,hPieces⟩ := exists_actual_continuous_reference_cofinite_pants_pieces
    D Pᵥ stock hg hn x hx
  exact exists_open_actual_reference_marked_moving_cofinite_source
    (ρ := pieces) stock hPieces hτ hConn root s

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
