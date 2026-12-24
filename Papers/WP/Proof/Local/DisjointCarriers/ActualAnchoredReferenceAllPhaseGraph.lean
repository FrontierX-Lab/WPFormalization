import Papers.WP.Proof.Local.DisjointCarriers.ActualOpenAnchoredReferenceGraphFrames
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceFixedSewingPhase

/-! The entire physical twist space is attached to an open length patch
through the same prescribed original sewing at its given base. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial

variable {n r : ℕ} {D : MulticurveCutData n r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths (x t).val c)}

/-- The original normalized sewing at the base continues to an open
length patch and every real physical phase, with its signed cuff data fixed. -/
theorem exists_actual_open_reference_graph_all_phases_through
    (hρ : ∀ c, Continuous fun t => (ρ t c).val) (s : X) (u : Fin r → ℝ)
    (F₀ : ReferencePantsGraphFrames D (x s) P (ρ s) u)
    (hPrim₀ : ∀ i j, prescribedReferenceCuffDeck D (x s) P (ρ s) i j ^ F₀.sign i j =
      physicalAxisTranslation (F₀.frame i j) ((x s).val i)) :
    ∃ (V : Set X) (hs : s ∈ V) (F : ∀ p : V × (Fin r → ℝ),
      ReferencePantsGraphFrames D (x p.1.val) P (ρ p.1.val) p.2),
      IsOpen V ∧ F (⟨s,hs⟩,u) = F₀ ∧ (∀ i, Continuous fun p => (F p).motion i) ∧
        (∀ p i j, (F p).sign i j = F₀.sign i j) ∧
        ∀ p i j, prescribedReferenceCuffDeck D (x p.1.val) P (ρ p.1.val) i j ^ (F p).sign i j =
          physicalAxisTranslation ((F p).frame i j) ((x p.1.val).val i) := by
  have hMotion₀ (i : Fin r) :
      F₀.motion i = oppositeSewingMotion (F₀.frame i 0) (F₀.frame i 1) (u i) :=
    (F₀.withPhysicalPhase_motion_same hPrim₀ i).symm
  obtain ⟨V,hs,G,hV,hFrames,_,hAt,hSigns,hPrim⟩ :=
    exists_actual_open_reference_pants_graph_frames_exact_base hρ (fun _ => u) continuous_const
      s F₀ hPrim₀ hMotion₀
  have hPrim' (t : V) (i : Fin r) (j : Fin 2) :
      prescribedReferenceCuffDeck D (x t.val) P (ρ t.val) i j ^ (G t).sign i j =
        physicalAxisTranslation ((G t).frame i j) ((x t.val).val i) := by
    rw [hSigns]
    exact hPrim t i j
  let F (p : V × (Fin r → ℝ)) := (G p.1).withPhysicalPhase (hPrim' p.1) p.2
  have hBase : F (⟨s,hs⟩,u) = F₀ :=
    ((G ⟨s,hs⟩).withPhysicalPhase_same (hPrim' ⟨s,hs⟩)).trans hAt
  have hMotion (i : Fin r) : Continuous fun p => (F p).motion i :=
    continuous_opposite_sewing_motion ((hFrames i 0).comp continuous_fst)
      ((hFrames i 1).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
  exact ⟨V,hs,F,hV,hBase,hMotion,fun p => hSigns p.1,fun p => hPrim' p.1⟩

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
