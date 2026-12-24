import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedLoopPhysicalAction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedTreePhysicalAction
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedPrescribedBaseGeometry
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedSelectedShoreLabels
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalNativeRepresentativeLift
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedRetwistMixedChamber

/-! Read the exact physical single-waist time in the actual mixed chamber
of the cofinite completion which refines its original selected waist. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
open WP.V5.Stage1.CoherentLift WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.Axial WP.RandomGeometry.PlanarCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {n m : ℕ} (A₀ : Fin m → PSLAxis Γ.val) (p : PSLAxis Γ.val)
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "B₀" => (Fin.snoc A₀ p : Fin (m+1) → PSLAxis Γ.val)
local notation "i" => Fin.last m

variable {R : CofiniteSurfaceGroup} {n₀ : ℕ} {P : PeripheralSystem R.val n₀} {L : Fin n₀ → ℝ}
  (rho : BorderedWP.MarkedRepresentation P L) {a : PSLAxis R.val} (S₀ : CutSides a)

include W₀ l hf β in
/-- An actual cofinite refinement of the original mixed marked waist
gives both original real-time physical action relations, using the correct
native loop or a labelled tree through its selected dividing edge. -/
theorem original_refined_mixed_selected_waist_has_physical_twists
    (hSimple : IsSimpleCut Γ.val B₀)
    (c : Vertex Γ.val A₀)
    (hGroup : rho.val.hom.range = Deck (componentSurface Γ.val A₀ c))
    (u v : Vertex Γ.val B₀) (huv : u ≠ v)
    (hU : range p.axis ⊆ frontier (componentRegion Γ.val B₀ u))
    (hV : range p.axis ⊆ frontier (componentRegion Γ.val B₀ v))
    (f : Deck R.val →* Deck Γ.val) (hBase : ∀ d, (f d : PSL2) = rho.val.hom d)
    (hLeft : ∀ g : FN.componentStabilizer a S₀.left, f g.val ∈ componentStabilizer Γ.val B₀ u)
    (hRight : ∀ g : FN.componentStabilizer a S₀.right, f g.val ∈ componentStabilizer Γ.val B₀ v)
    (hNoOrbit : IsSeparatingCut S₀ → ∀ d : Deck Γ.val, d • u ≠ v)
    (hStable : ∀ S₁ : NonseparatingSides S₀, f S₁.stableLetter • u = v)
    (P₀ : SL(2,ℝ)) (hNorm : NormalizesImageAxis rho.val a.deck P₀)
    (hFrame : range p.axis = range (conjugateAxis P₀))
    (t : ℝ) :
    (IsSeparatingCut S₀ → ∃ tau : BorderedWP.MarkedRepresentation P L,
      SeparatingTwistRelation S₀ rho.val tau.val P₀ t) ∧
    ∀ S₁ : NonseparatingSides S₀, ∃ tau : BorderedWP.MarkedRepresentation P L,
      NonseparatingTwistRelation S₁ rho.val tau.val P₀ t := by
  let κ := prescribedNativeTuple Γ.val l B₀
  obtain ⟨hi,hs,hd⟩ := prescribedNativeTuple_simple_disjoint Γ.val l B₀ hSimple
  let K := nativeReferencePSLAxis Γ.val l ∘ κ
  let D := cutData l.group κ hi hs hd hf β
  have hTrace (j : Fin (m+1)) : pslAxisTrace Γ.val (B₀ j) = pslAxisTrace Γ.val (K j) := by
    obtain ⟨d,hd⟩ := original_native_reference_axis_is_original_lift Γ.val l B₀ j
    exact original_cut_trace_from_deck_translate Γ.val _ _ d hd
  obtain ⟨V,hVR,hVE,_⟩ := original_cut_chambers_of_equal_traces Γ.val B₀ K hTrace
  obtain ⟨d₀,hD₀⟩ := original_native_reference_axis_is_original_lift Γ.val l B₀ i
  have hD₀' : (fun z : ℍ => (d₀ : PSL2)⁻¹ • z) '' range (K i).axis = range p.axis := by
    change (fun z : ℍ => (d₀ : PSL2) • z) '' range (B₀ i).axis = range (K i).axis at hD₀
    rw [←hD₀,image_image]
    change (fun z : ℍ => (d₀ : PSL2)⁻¹ • ((d₀ : PSL2) • z)) '' range (B₀ i).axis = _
    simp only [inv_smul_smul,image_id',Fin.snoc_last]
  have hRaw : (originalLiftedWall Γ.val K i d₀⁻¹).val = range p.axis := hD₀'
  have hKu : (originalLiftedWall Γ.val K i d₀⁻¹).val ⊆ frontier (componentRegion Γ.val K (V u)) := by
    rwa [hRaw,hVR]
  have hKv : (originalLiftedWall Γ.val K i d₀⁻¹).val ⊆ frontier (componentRegion Γ.val K (V v)) := by
    rwa [hRaw,hVR]
  have hLoop : D.edgeVertex (i,0) = D.edgeVertex (i,1) ↔ ∃ d : Deck Γ.val, d • u = v := by
    have h := original_refined_selected_side_is_loop_iff Γ l κ hi hs hd hf β i d₀⁻¹
      (V u) (V v) (fun he => huv (V.injective he)) hKu hKv
    refine h.trans ?_
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨d,V.injective ((hVE d u).trans hd)⟩
    · rintro ⟨d,hd⟩
      exact ⟨d,(hVE d u).symm.trans (congrArg V hd)⟩
  have hConn := cut_connected l.group κ hi hs hd hf β
  obtain ⟨root,_⟩ := hConn.1
  have hTreeSelect : ∃ (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin (m+1)),
      T.IsTree ∧ (∀ e, edgePair D (label e) = e.val) ∧
      (D.edgeVertex (i,0) ≠ D.edgeVertex (i,1) → ∃ e, label e = i) := by
    by_cases he : D.edgeVertex (i,0) = D.edgeVertex (i,1)
    · obtain ⟨T,_,hT,label,_,hL,_,_⟩ := labelled_spanning_tree_placement_of_group D hConn root
        (fun _ => (1 : PSL2))
      exact ⟨T,label,hT,hL,fun h => (h he).elim⟩
    · obtain ⟨T,label,_,hT,hL,hi⟩ := original_labelled_spanning_tree_through_edge D hConn i he
      exact ⟨T,label,hT,hL,fun _ => hi⟩
  obtain ⟨T,label,hT,hLabel,hSelected⟩ := hTreeSelect
  let st := native_marked_vertex_stable l.group κ hi hs hd hf β
  let x : PositiveLengths (m+1) := ⟨fun j => Classes.length l.group (κ j),fun j => Classes.length_pos l.group (κ j)⟩
  obtain ⟨ρ,s,q,B,C,P₁,hRoot,hTree,hPaths,hDeck,hSimple₁,hTrace₁,hLift₁,hAxis,hCh,hGroup₁,hP⟩ :=
    original_refined_prescribed_base_geometry_on_tree W₀ Γ l κ hi hs hd hf β root T hT label hLabel
  let F := actual_prescribed_graph_frames W₀ D st x ρ (fun _ => 0)
  have hTraceB (j : Fin (m+1)) : pslAxisTrace Γ.val (B₀ j) = pslAxisTrace Γ.val (B j) :=
    (hTrace j).trans (hTrace₁ j)
  obtain ⟨E,hER,hEA,hEG⟩ := original_cut_chambers_of_equal_traces Γ.val B₀ B hTraceB
  obtain ⟨d₁,hD₁⟩ := hLift₁ i
  let d := (d₁*d₀)⁻¹
  have hLine : (originalLiftedWall Γ.val B i d).val = range p.axis := by
    change (fun z : ℍ => (d : PSL2) • z) '' range (B i).axis = _
    rw [←hD₁,image_image]
    change (fun z : ℍ => ((d₁ : PSL2)*(d₀ : PSL2))⁻¹ • ((d₁ : PSL2) • z)) '' range (K i).axis = _
    rw [mul_inv_rev]
    simp only [mul_smul,inv_smul_smul]
    exact hD₀'
  have hU' : (originalLiftedWall Γ.val B i d).val ⊆ frontier (componentRegion Γ.val B (E u)) := by
    rwa [hLine,hER]
  have hV' : (originalLiftedWall Γ.val B i d).val ⊆ frontier (componentRegion Γ.val B (E v)) := by
    rwa [hLine,hER]
  have hMem (g : Deck Γ.val) (v : Vertex Γ.val B) :
      g ∈ componentStabilizer Γ.val B v ↔ (g : PSL2) ∈ Deck (componentSurface Γ.val B v) := by
    constructor
    · exact fun h => Subgroup.mem_map.mpr ⟨g,h,rfl⟩
    · rintro ⟨d,hd,he⟩
      exact (Subtype.ext he : d = g) ▸ hd
  have hLeft' (g : FN.componentStabilizer a S₀.left) : f g.val ∈ componentStabilizer Γ.val B (E u) := by
    rw [hMem,hEG]
    exact Subgroup.mem_map.mpr ⟨f g.val,hLeft g,rfl⟩
  have hRight' (g : FN.componentStabilizer a S₀.right) : f g.val ∈ componentStabilizer Γ.val B (E v) := by
    rw [hMem,hEG]
    exact Subgroup.mem_map.mpr ⟨f g.val,hRight g,rfl⟩
  have hStable' (S₁ : NonseparatingSides S₀) : f S₁.stableLetter • E u = E v := by
    change componentAction Γ.val B (f S₁.stableLetter) (E u) = E v
    rw [←hEA]
    exact congrArg E (hStable S₁)
  let ι : Fin m → Fin (m+1) := Fin.castSucc
  have hι : Injective ι := Fin.castSucc_injective _
  have hTraceC (j : Fin m) : pslAxisTrace Γ.val (A₀ j) = pslAxisTrace Γ.val ((B ∘ ι) j) := by
    simpa only [ι,Function.comp_apply,Fin.snoc_castSucc] using hTraceB (ι j)
  obtain ⟨E₀,_,_,hGroup₀⟩ := original_cut_chambers_of_equal_traces Γ.val A₀ (B ∘ ι) hTraceC
  have hG : rho.val.hom.range = Deck (componentSurface Γ.val (B ∘ ι) (E₀ c)) := hGroup.trans (hGroup₀ c).symm
  have hMixed : F.original_retwist_mixed_admissible q root hPaths s Γ.val hDeck P L f := by
    unfold original_retwist_mixed_admissible
    intro z
    obtain ⟨Λ,_,_,hΛ,_,_,_,hA⟩ := F.actual_prescribed_retwist_retains_mixed_chamber q root hPaths hRoot
      s z Γ B P₁ hDeck hSimple₁ hAxis hP ι hι (E₀ c) rho hG
    have hF : actualCoarseChamberDeckEmbedding (B ∘ ι) (E₀ c) rho hG = f := by
      apply MonoidHom.ext
      intro d
      apply Subtype.ext
      exact (hBase d).symm
    unfold transportedCoarseChamberRepresentation at hA
    rw [hF] at hA
    exact ⟨Λ.val,hΛ,hA⟩
  refine ⟨fun hSep => ?_,fun S₁ => ?_⟩
  · obtain ⟨e,he⟩ := hSelected (fun h => by
      obtain ⟨d,hd⟩ := hLoop.mp h
      exact hNoOrbit hSep d hd)
    rw [←he] at hU' hV' hLine
    exact actual_original_prescribed_tree_gives_marked_dividing_twist F q root hPaths s Γ.val B hDeck
      rho S₀ f hSimple₁ hBase T label hTree C hCh hGroup₁ hAxis e
      (E u) (E v) (fun he => huv (E.injective he)) d hU' hV' hLeft' hRight' P₀ hNorm
      (hLine.trans hFrame) hMixed t
  · exact actual_original_prescribed_loop_gives_marked_HNN_twist F q root hPaths s Γ.val B hDeck
      rho S₁ f hRoot hSimple₁ hBase T hT.connected label hLabel hTree C hCh hGroup₁ hAxis i
      (hLoop.mpr ⟨f S₁.stableLetter,hStable S₁⟩) (E u) (E v) (fun he => huv (E.injective he))
      d hU' hV' hLeft' (hStable' S₁) P₀ hNorm (hLine.trans hFrame) hMixed t

#print axioms original_refined_mixed_selected_waist_has_physical_twists

end WP.V5.BoundaryRelabelProposal
