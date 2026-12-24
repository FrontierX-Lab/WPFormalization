import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedReferenceInitialSewing
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCutTraceCongruence
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceFixedPhaseTreePlacement

/-! The moving physical graph starts with exactly the deck group and the
embedded cutting geodesics of the given original cofinite surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.GenuineChildCut WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.CoherentLift WP.V5.ActualCutFibre
open WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps WP.RandomGeometry.PlanarCut GraphSeam

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "D" => cutData l.group κ hi hs hd hf β
local notation "A₀" => (nativeReferencePSLAxis Γ.val l ∘ κ)

set_option maxHeartbeats 1600000 in
-- The group equality transports all dependent original cut and cusp data at once.
/-- The real phase family recovers the original labelled cut, original
marked chamber geometry and actual peripheral system at its base phase. -/
theorem exists_actual_refined_reference_phase_base
    (R : Fin (D).components → CofiniteSurfaceGroup)
    (P : ∀ c, PeripheralSystem (R c).val ((D).boundaryCount c))
    (S : ∀ c, ReferencePants (R c) (P c) ((D).genus c))
    (root : Fin (D).components)
    (T : SimpleGraph (Fin (D).components)) (hT : T.IsTree) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val) :
    let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),
      fun i => Classes.length_pos l.group (κ i)⟩
    ∃ (ρ : ∀ c, BorderedWP.MarkedRepresentation (P c) ((D).boundaryLengths x.val c))
      (s : Fin r → ℝ) (F : ReferencePantsGraphFrames D x P ρ s)
      (hPrim : ∀ e j, prescribedReferenceCuffDeck D x P ρ e j ^ F.sign e j =
        physicalAxisTranslation (F.frame e j) (x.val e))
      (q : Fin (D).components → C((Fin r → ℝ), PSL2)) (B : Fin r → PSLAxis Γ.val)
      (C : Fin (D).components → Vertex Γ.val B) (Q : PeripheralSystem Γ.val n),
      let q₀ := fun c => q c s
      let F₀ := F.withPhysicalPhase hPrim s
      let A := F₀.nativeAlgebra q₀
      q root = 1 ∧
      (∀ e t, q ((D).edgeVertex (label e, 1)) t * (F.withPhysicalPhase hPrim t).motion (label e) =
        q ((D).edgeVertex (label e, 0)) t) ∧
      (∀ a b, ∃ w : Word (referenceFixedPhaseContinuousAlgebra F hPrim q) a b, w.eval = 1) ∧
      Deck Γ.val = generated A ∧ IsSimpleCut Γ.val B ∧
      (∀ i, pslAxisTrace Γ.val (A₀ i) = pslAxisTrace Γ.val (B i)) ∧
      (∀ i, ∃ d : Deck Γ.val, (fun z : ℍ => (d : PSL2) • z) '' range (A₀ i).axis =
        range (B i).axis) ∧
      (∀ i, range (B i).axis = F₀.placedAxis q₀ (i, 1)) ∧
      (∀ c, componentRegion Γ.val B (C c) = placedInterior (ρ := ρ) q₀ c) ∧
      (∀ c, Deck (componentSurface Γ.val B (C c)) = A.group c) ∧
      ∀ j, (Q.generator j : PSL2) = placedCuspDeck (ρ := ρ) q₀ j := by
  obtain ⟨ρ,s,F,p,hRoot₀,hTree₀,_,hPrim,_,hDeck₀,hWall,_⟩ :=
    exists_actual_refined_reference_initial_sewing_on_tree Γ l κ hi hs hd hf β
      R P S root T hT label hLabel
  obtain ⟨q,hRoot,hPlace,hTree,hPaths⟩ := F.exists_actual_reference_fixed_phase_tree_placement
    hPrim T hT label hLabel root (fun c => (p c : PSL2))
      (congrArg (fun d : Deck Γ.val => (d : PSL2)) hRoot₀) hTree₀
  have hq : (fun c => q c s) = fun c => (p c : PSL2) := funext hPlace
  have hF := F.withPhysicalPhase_same hPrim
  have hDeck : Deck Γ.val = generated ((F.withPhysicalPhase hPrim s).nativeAlgebra
      (fun c => q c s)) := by simpa only [hF,hq] using hDeck₀
  have hBasePaths := continuous_reference_length_identity_paths
    (fun t => F.withPhysicalPhase hPrim t) (fun _ _ => continuous_const)
    (F.continuous_withPhysicalPhase_motion hPrim) (fun e : Fin r × Fin 2 => F.sign e.1 e.2)
    (fun _ _ => rfl) q hPaths s
  have hBaseRoot : q root s = 1 :=
    congrArg (fun f : C((Fin r → ℝ), PSL2) => f s) hRoot
  obtain ⟨Γ',B,hD,_,_,hSimple,hCut,C,Q,hC,hQ⟩ :=
    (F.withPhysicalPhase hPrim s).actual_cofinite_parent_marked_geometry
      (fun c => q c s) (actual_childCuffAtlas (ρ := ρ)) root hBaseRoot hBasePaths
  have hΓ : Γ' = Γ := by
    apply Subtype.ext
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe (hD.trans hDeck.symm)
  subst Γ'
  have hLift (i : Fin r) : ∃ d : Deck Γ.val, (fun z : ℍ => (d : PSL2) • z) ''
      range (A₀ i).axis = range (B i).axis := by
    obtain ⟨d,hd⟩ := hWall i
    refine ⟨d,?_⟩
    rw [(hCut i).2.1,hF,hq,hd]
    rfl
  refine ⟨ρ,s,F,hPrim,q,B,C,Q,hRoot,hTree,hPaths,hDeck,hSimple,?_,hLift,
    fun i => (hCut i).2.1,fun c => (hC c).1,fun c => (hC c).2.2,hQ⟩
  intro i
  obtain ⟨d,hd⟩ := hLift i
  exact original_cut_trace_from_deck_translate Γ.val _ _ d hd

end WP.V5.BoundaryRelabelProposal
