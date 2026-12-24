import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenReferenceMovingCofiniteSource
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceFixedSewingPhase
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology

/-! A single local length patch supports the entire real twist space,
with the same normalized inward frames and original marked deck words. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.BorderedSource GraphSeam
open WP.Geometry.HyperbolicModel.Axial

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}

/-- Local normalized marked frames depend on length alone. All real
physical phases have jointly continuous exact sewing motions over this patch. -/
theorem exists_actual_open_reference_graph_all_phases
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (s : X) :
    ∃ (V : Set X) (F : ∀ p : V × (Fin r → ℝ),
        ReferencePantsGraphFrames D (x p.1.val) Pᵥ (ρ p.1.val) p.2)
      (σ : Fin r × Fin 2 → ℤ),
      IsOpen V ∧ s ∈ V ∧ (∀ e, Continuous fun p => (F p).motion e) ∧
        (∀ p e j, (F p).sign e j = σ (e,j)) ∧
        ∀ p e j, prescribedReferenceCuffDeck D (x p.1.val) Pᵥ (ρ p.1.val) e j ^ σ (e,j) =
          physicalAxisTranslation ((F p).frame e j) ((x p.1.val).val e) := by
  obtain ⟨V,G,σ,hOpen,hs,hFrame,_,hSign,hPrim⟩ :=
    exists_actual_open_reference_pants_graph_frames hρ (fun _ => 0) continuous_const s
  have hPrim' (t : V) (e : Fin r) (j : Fin 2) :
      prescribedReferenceCuffDeck D (x t.val) Pᵥ (ρ t.val) e j ^ (G t).sign e j =
        physicalAxisTranslation ((G t).frame e j) ((x t.val).val e) := by
    rw [hSign]
    exact hPrim t e j
  let F (p : V × (Fin r → ℝ)) := (G p.1).withPhysicalPhase (hPrim' p.1) p.2
  have hMotion (e : Fin r) : Continuous fun p => (F p).motion e :=
    continuous_opposite_sewing_motion ((hFrame e 0).comp continuous_fst)
      ((hFrame e 1).comp continuous_fst) ((continuous_apply e).comp continuous_snd)
  exact ⟨V,F,σ,hOpen,hs,hMotion,fun p => hSign p.1,fun p => hPrim p.1⟩

/-- The same marked cofinite graph exists on the whole local product
of varying lengths and all real physical twists, with based identity at
any chosen starting phase. -/
theorem exists_actual_open_reference_marked_all_phase_cofinite_graph
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hρ : ∀ c, Continuous fun t => (ρ t c).val)
    (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components) (s : X) (u : Fin r → ℝ) :
    ∃ (V : Set X) (hs : s ∈ V), IsOpen V ∧
      ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n)
        (f : V × (Fin r → ℝ) → FN.MarkedRepresentation P),
        Continuous f ∧ (∀ a : Deck R.val, (f (⟨s,hs⟩,u)).val.hom a = a.val) ∧
          ∀ p, ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val),
            (f p).val.hom.range = Deck Γ.val ∧ IsSimpleCut Γ.val cut ∧
            ∀ i, (cut i).period = (x p.1.val).val i := by
  obtain ⟨V,F,σ,hOpen,hs,hF,hσ,hPrim⟩ := exists_actual_open_reference_graph_all_phases hρ s
  have hEval (c : Fin D.components) (a : Deck (Rᵥ c).val) :
      Continuous fun p : V × (Fin r → ℝ) => (ρ p.1.val c).val.hom a :=
    (continuous_representation_evaluation _ a).comp
      ((hρ c).comp (continuous_subtype_val.comp continuous_fst))
  let hσ' (p : V × (Fin r → ℝ)) (e : Fin r × Fin 2) := hσ p e.1 e.2
  obtain ⟨q,_,_,_,_,hRoot,_,_,hPaths⟩ :=
    exists_continuous_reference_length_placement F hEval hF σ hσ' hConn root
  have hPrim' (p : V × (Fin r → ℝ)) (i : Fin r) (j : Fin 2) :
      prescribedReferenceCuffDeck D (x p.1.val) Pᵥ (ρ p.1.val) i j ^ (F p).sign i j =
        physicalAxisTranslation ((F p).frame i j) ((x p.1.val).val i) := by
    rw [hσ]
    exact hPrim p i j
  obtain ⟨R,P,f,hf,hBase,hGeom⟩ := exists_actual_self_marked_reference_moving_cofinite_graph
    F hEval hF σ hσ' q root hPaths stock hRoot hPrim' (⟨s,hs⟩,u)
  refine ⟨V,hs,hOpen,R,P,f,hf,hBase,fun p => ?_⟩
  obtain ⟨Γ,cut,_,_,hRange,hSimple,hCut,_,_⟩ := hGeom p
  exact ⟨Γ,cut,hRange,hSimple,fun i => (hCut i).1⟩

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
