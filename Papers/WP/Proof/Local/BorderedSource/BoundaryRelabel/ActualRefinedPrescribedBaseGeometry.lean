import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedPrescribedInitialSewing
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCutTraceCongruence
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphMarkedGeometry

/-! Read the actual prescribed root geometry in the same original
cofinite parent, with exactly the original native downstair traces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.GenuineChildCut WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.CoherentLift WP.V5.ActualCutFibre WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps WP.RandomGeometry.PlanarCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "D" => cutData l.group κ hi hs hd hf β
local notation "A₀" => (nativeReferencePSLAxis Γ.val l ∘ κ)

/-- The inverse family has an actual initial tuple on the same original
cofinite group, with each true named trace and precisely placed chamber. -/
theorem original_refined_prescribed_base_geometry_on_tree
    (root : Fin (D).components)
    (T : SimpleGraph (Fin (D).components)) (hT : T.IsTree) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val) :
    let st := native_marked_vertex_stable l.group κ hi hs hd hf β
    let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),fun i => Classes.length_pos l.group (κ i)⟩
    ∃ (ρ : ∀ c, PieceRepresentation W₀ D st x.val c) (s : Fin r → ℝ)
      (q : Fin (D).components → C(Fin r → ℝ,PSL2)) (A : Fin r → PSLAxis Γ.val)
      (C : Fin (D).components → Vertex Γ.val A) (P : PeripheralSystem Γ.val n),
      let F := actual_prescribed_graph_frames W₀ D st x ρ (fun _ => 0)
      let Q := fun c => q c s
      let J := (F.physicalRetwist s).nativeAlgebra Q
      q root = 1 ∧
      (∀ e t, q ((D).edgeVertex (label e,1)) t * (F.physicalRetwist t).motion (label e) =
        q ((D).edgeVertex (label e,0)) t) ∧
      (∀ a b, ∃ u : Word (F.continuousRetwistAlgebra q) a b, u.eval = 1) ∧
      Deck Γ.val = generated J ∧ IsSimpleCut Γ.val A ∧
      (∀ i, pslAxisTrace Γ.val (A₀ i) = pslAxisTrace Γ.val (A i)) ∧
      (∀ i, ∃ d : Deck Γ.val, (fun z : ℍ => (d : PSL2) • z) '' range (A₀ i).axis = range (A i).axis) ∧
      (∀ i, range (A i).axis = (F.physicalRetwist s).placedAxis Q (i,1)) ∧
      (∀ c, componentRegion Γ.val A (C c) = placedInterior (ρ := ρ) Q c) ∧
      (∀ c, Deck (componentSurface Γ.val A (C c)) = J.group c) ∧
      ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) Q j := by
  let st := native_marked_vertex_stable l.group κ hi hs hd hf β
  let x : PositiveLengths r := ⟨fun i => Classes.length l.group (κ i),fun i => Classes.length_pos l.group (κ i)⟩
  obtain ⟨ρ,s,q,hRoot,hTree,hPaths,hDeck,_,hAxis,_⟩ :=
    original_refined_cut_inverse_prescribed_retwist_on_tree W₀ Γ l κ hi hs hd hf β root T hT label hLabel
  let F := actual_prescribed_graph_frames W₀ D st x ρ (fun _ => 0)
  have hP (a b : Fin (D).components) :
      ∃ w : Word ((F.physicalRetwist s).nativeAlgebra (fun c => q c s)) a b, w.eval = 1 := by
    obtain ⟨u,hu⟩ := hPaths a b
    refine ⟨F.continuousRetwistWordAt q s u,?_⟩
    rw [PrescribedGraphFrames.continuousRetwistWordAt_eval,hu,map_one]
  have hQ : q root s = 1 := congrArg (fun f : C(Fin r → ℝ,PSL2) => f s) hRoot
  obtain ⟨Γ',A,hD,_,_,hSimple,hCut,C,P,hC,hP⟩ := (F.physicalRetwist s).actual_cofinite_parent_marked_geometry
    (fun c => q c s) (original_childCuffAtlas (ρ := ρ)) root hQ hP
  have hΓ : Γ' = Γ := by
    apply Subtype.ext
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe (hD.trans hDeck.symm)
  subst Γ'
  have hTrace (i : Fin r) : pslAxisTrace Γ.val (A₀ i) = pslAxisTrace Γ.val (A i) := by
    obtain ⟨d,hd⟩ := hAxis i
    apply original_cut_trace_from_deck_translate Γ.val _ _ d
    rw [(hCut i).2.1,hd]
    rfl
  have hLift (i : Fin r) : ∃ d : Deck Γ.val, (fun z : ℍ => (d : PSL2) • z) '' range (A₀ i).axis = range (A i).axis := by
    obtain ⟨d,hd⟩ := hAxis i
    refine ⟨d,?_⟩
    rw [(hCut i).2.1,hd]
    rfl
  exact ⟨ρ,s,q,A,C,P,hRoot,hTree,hPaths,hDeck,hSimple,hTrace,hLift,fun i => (hCut i).2.1,
    fun c => (hC c).1,fun c => (hC c).2.2,hP⟩

#print axioms original_refined_prescribed_base_geometry_on_tree

end WP.V5.BoundaryRelabelProposal
