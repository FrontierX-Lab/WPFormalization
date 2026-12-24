import Papers.WP.Proof.Local.DisjointCarriers.ReferenceFixedPhaseGraphReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTreeGeometricDividingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualLoopGeometricHNNTwist

/-! Read an unreduced real phase change on the actual original cofinite
graph. The based names of the vertex and seam words come from evaluation
of one continuous reference graph with fixed physical lengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.BoundaryRelabelProposal WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.RandomGeometry.PlanarCut GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ} (F : ReferencePantsGraphFrames D x Pᵥ ρ τ)
  (hPrim : ∀ e j, prescribedReferenceCuffDeck D x Pᵥ ρ e j ^ F.sign e j =
    physicalAxisTranslation (F.frame e j) (x.val e))

variable (q : Fin D.components → C((Fin r → ℝ), PSL2)) (root : Fin D.components)

variable (hPaths : ∀ a b, ∃ w : Word (referenceFixedPhaseContinuousAlgebra F hPrim q) a b,
  w.eval = 1)

local notation "Btw" => (referenceFixedPhaseGraphBetween F hPrim q root hPaths)

variable (s : (Fin r → ℝ)) (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
  (hDeck : Deck Γ = generated ((F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s)))

variable {R : CofiniteSurfaceGroup} {n₀ : ℕ} {P : PeripheralSystem R.val n₀} {L : Fin n₀ → ℝ}
  (rho : BorderedWP.MarkedRepresentation P L) {a : PSLAxis R.val} (S₀ : CutSides a)
  (f : Deck R.val →* Deck Γ)

include hDeck hPaths root in
private def referencePhaseDeckEquiv (t : (Fin r → ℝ)) (Λ : SurfaceGroup)
    (hΛ : Deck Λ = generated ((F.withPhysicalPhase hPrim t).nativeAlgebra (fun c => q c t))) :
    Deck Γ ≃* Deck Λ :=
  (MulEquiv.subgroupCongr hDeck).trans ((Btw s t).trans (MulEquiv.subgroupCongr hΛ.symm))

include f hDeck hPaths in
/-- The target phases retain the same genuine original marked mixed
chamber, read through the based graph-word equivalences. -/
def ReferenceFixedPhaseAdmissible : Prop :=
  ∀ t, ∃ (Λ : SurfaceGroup)
    (hΛ : Deck Λ = generated ((F.withPhysicalPhase hPrim t).nativeAlgebra (fun c => q c t))),
    BorderedWP.MixedAdmissible P L
      ⟨(Deck Λ).subtype.comp ((referencePhaseDeckEquiv F hPrim q root hPaths s Γ hDeck
        t Λ hΛ).toMonoidHom.comp f)⟩

local notation "GPhase" => (referencePhaseDeckEquiv F hPrim q root hPaths s Γ hDeck)

variable (hBase : ∀ d, (f d : PSL2) = rho.val.hom d)
  (hSimple : IsSimpleCut Γ cut)
  (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r)
  (hTree : ∀ e t, q (D.edgeVertex (label e, 1)) t *
    (F.withPhysicalPhase hPrim t).motion (label e) = q (D.edgeVertex (label e, 0)) t)
  (C : Fin D.components → Vertex Γ cut)
  (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) (fun c => q c s) i)
  (hGroup : ∀ i, Deck (componentSurface Γ cut (C i)) =
    ((F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s)).group i)
  (hAxis : ∀ i, range (cut i).axis =
    (F.withPhysicalPhase hPrim s).placedAxis (fun c => q c s) (i, 1))

include hGroup in
private theorem reference_fixed_phase_stabilizer_readout
    (t : Fin r → ℝ) (Λ : SurfaceGroup)
    (hΛ : Deck Λ = generated ((F.withPhysicalPhase hPrim t).nativeAlgebra (fun c => q c t)))
    (c : Fin D.components) (g : componentStabilizer Γ cut (C c)) :
    (GPhase t Λ hΛ g.val : PSL2) =
      (q c t * (q c s)⁻¹) * (g.val : PSL2) * (q c t * (q c s)⁻¹)⁻¹ := by
  have hg : (g.val : PSL2) ∈
      ((F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s)).group c := by
    rw [← hGroup]
    exact Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩
  have he : MulEquiv.subgroupCongr hDeck g.val =
      vertexInGenerated c (⟨g.val,hg⟩ :
        ((F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s)).group c) := Subtype.ext rfl
  change (Btw s t (MulEquiv.subgroupCongr hDeck g.val) : PSL2) = _
  rw [he]
  exact F.reference_fixed_phase_vertex_readout hPrim q root hPaths s t c _

set_option maxHeartbeats 1100000 in
-- Use the true indicated lifted wall in the original and developed parents.
include hBase hSimple hTree C hCh hGroup hAxis in
/-- An actual dividing cuff in the chosen tree gives every real
original physical dividing twist in the same marked chamber. -/
theorem actual_reference_tree_gives_marked_dividing_twist
    (e : T.edgeSet) (u v : Vertex Γ cut) (huv : u ≠ v) (d : Deck Γ)
    (hU : (originalLiftedWall Γ cut (label e) d).val ⊆ frontier (componentRegion Γ cut u))
    (hV : (originalLiftedWall Γ cut (label e) d).val ⊆ frontier (componentRegion Γ cut v))
    (hLeft : ∀ g : FN.componentStabilizer a S₀.left, f g.val ∈ componentStabilizer Γ cut u)
    (hRight : ∀ g : FN.componentStabilizer a S₀.right, f g.val ∈ componentStabilizer Γ cut v)
    (P₀ : SL(2, ℝ)) (hNorm : NormalizesImageAxis rho.val a.deck P₀)
    (hOld : (originalLiftedWall Γ cut (label e) d).val = range (conjugateAxis P₀))
    (hMixed : ReferenceFixedPhaseAdmissible (P := P) (L := L) F hPrim q root hPaths s Γ hDeck f)
    (t : ℝ) :
    ∃ tau : BorderedWP.MarkedRepresentation P L,
      SeparatingTwistRelation S₀ rho.val tau.val P₀ t := by
  let i := label e
  let seam := ((F.withPhysicalPhase hPrim s)).forwardParentDeck (fun c => q c s) Γ hDeck i
  let W := originalLiftedWall Γ cut i 1
  obtain ⟨hn,h₀,h₁,hMoved,Q₀,hFrame,hTime⟩ :=
    F.reference_fixed_phase_initial_edge hPrim q hPaths s Γ cut hDeck C hCh hAxis i d
  have he : seam = 1 := by
    apply Subtype.ext
    change ((F.withPhysicalPhase hPrim s)).forward (fun c => q c s) i = 1
    rw [forward,hTree e s,mul_inv_cancel]
  change seam • C (D.edgeVertex (i, 0)) ≠ C (D.edgeVertex (i, 1)) at hn
  change W.val ⊆ frontier (componentRegion Γ cut (seam • C (D.edgeVertex (i, 0)))) at h₀
  rw [he,one_smul] at hn h₀
  apply original_tree_geometric_retwist_realizes_dividing rho S₀ Γ cut f hBase hSimple
    (C (D.edgeVertex (i, 0))) (C (D.edgeVertex (i, 1))) u v d W hn h₀ h₁ huv
    (hMoved.symm ▸ hU) (hMoved.symm ▸ hV)
    hLeft hRight Q₀ P₀ hNorm hFrame (hMoved.trans hOld) _ t
  intro w
  classical
  let t₀ := Function.update s i (s i + w)
  obtain ⟨Λ,hΛ,hM⟩ := hMixed t₀
  let l := q (D.edgeVertex (i, 0)) t₀ * (q (D.edgeVertex (i, 0)) s)⁻¹
  let r := q (D.edgeVertex (i, 1)) t₀ * (q (D.edgeVertex (i, 1)) s)⁻¹
  refine ⟨Λ,GPhase t₀ Λ hΛ,l,r,hM,?_,?_,?_⟩
  · exact F.reference_fixed_phase_stabilizer_readout hPrim q root hPaths s Γ cut hDeck
      C hGroup t₀ Λ hΛ (D.edgeVertex (i, 0))
  · exact F.reference_fixed_phase_stabilizer_readout hPrim q root hPaths s Γ cut hDeck
      C hGroup t₀ Λ hΛ (D.edgeVertex (i, 1))
  · have hs : t₀ i - s i = w := by simp [t₀]
    rw [hTime,← hs]
    dsimp only [l,r]
    rw [← hTree e t₀,← hTree e s,F.withPhysicalPhase_motion_difference hPrim s t₀ i]
    dsimp only [i]
    group

set_option maxHeartbeats 1100000 in
-- Transport the original stable letter through the common based seam evaluation.
include hBase hSimple hTree C hCh hGroup hAxis in
/-- An actual loop cuff gives every unreduced real original HNN twist
in the same marked mixed chamber. -/
theorem actual_reference_loop_gives_marked_HNN_twist
    (hRoot : q root = 1) (hT : T.Connected) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (i : Fin r) (hLoop : (D.edgeVertex (i, 0)) = (D.edgeVertex (i, 1)))
    (S₁ : NonseparatingSides S₀) (u v : Vertex Γ cut) (huv : u ≠ v) (d : Deck Γ)
    (hU : (originalLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut u))
    (hV : (originalLiftedWall Γ cut i d).val ⊆ frontier (componentRegion Γ cut v))
    (hLeft : ∀ g : FN.componentStabilizer a S₀.left, f g.val ∈ componentStabilizer Γ cut u)
    (hStable : f S₁.stableLetter • u = v)
    (P₀ : SL(2, ℝ)) (hNorm : NormalizesImageAxis rho.val a.deck P₀)
    (hOld : (originalLiftedWall Γ cut i d).val = range (conjugateAxis P₀))
    (hMixed : ReferenceFixedPhaseAdmissible (P := P) (L := L) F hPrim q root hPaths s Γ hDeck f)
    (t : ℝ) :
    ∃ tau : BorderedWP.MarkedRepresentation P L,
      NonseparatingTwistRelation S₁ rho.val tau.val P₀ t := by
  let seam := ((F.withPhysicalPhase hPrim s)).forwardParentDeck (fun c => q c s) Γ hDeck i
  let W := originalLiftedWall Γ cut i 1
  obtain ⟨hn,h₀,h₁,hMoved,Q₀,hFrame,hTime⟩ :=
    F.reference_fixed_phase_initial_edge hPrim q hPaths s Γ cut hDeck C hCh hAxis i d
  change seam • C (D.edgeVertex (i, 0)) ≠ C (D.edgeVertex (i, 1)) at hn
  change W.val ⊆ frontier (componentRegion Γ cut (seam • C (D.edgeVertex (i, 0)))) at h₀
  rw [hLoop] at hn h₀
  apply original_loop_geometric_retwist_realizes_HNN rho S₁ Γ cut f hBase hSimple
    (C (D.edgeVertex (i, 1))) u v seam d W (Ne.symm hn) h₁ h₀ huv
    (hMoved.symm ▸ hU) (hMoved.symm ▸ hV)
    hLeft hStable Q₀ P₀ hNorm hFrame (hMoved.trans hOld) _ t
  intro w
  classical
  let t₀ := Function.update s i (s i + w)
  have hOther : ∀ j, j ≠ i → t₀ j = s j := fun j hj => by simp [t₀,Function.update_of_ne hj]
  have hExcluded (e : T.edgeSet) : label e ≠ i := by
    intro he
    apply T.not_isDiag_of_mem_edgeSet e.property
    rw [← hLabel e,he,edgePair]
    simp [hLoop]
  have hRoot' (v : (Fin r → ℝ)) : q root v = 1 :=
    congrArg (fun u : C((Fin r → ℝ), PSL2) => u v) hRoot
  obtain ⟨hPlacement,hSeam⟩ := F.withPhysicalPhase_single_non_tree_edge hPrim
    (fun c v => q c v) s t₀ T label hT hLabel hTree root hRoot' i hExcluded hOther
  obtain ⟨Λ,hΛ,hM⟩ := hMixed t₀
  refine ⟨Λ,GPhase t₀ Λ hΛ,hM,fun g => ?_,?_⟩
  · have h := F.reference_fixed_phase_stabilizer_readout hPrim q root hPaths s Γ cut hDeck
      C hGroup t₀ Λ hΛ (D.edgeVertex (i, 1)) g
    simpa only [hPlacement,mul_inv_cancel,one_mul,inv_one,mul_one] using h
  · have he : MulEquiv.subgroupCongr hDeck seam = seamInGenerated
      (A := (F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s)) (i, 1) :=
      Subtype.ext rfl
    change (Btw s t₀ (MulEquiv.subgroupCongr hDeck seam) : PSL2) =
      physicalAxisTranslation Q₀ w * (seam : PSL2)
    rw [he,F.reference_fixed_phase_forward_readout hPrim q root hPaths s t₀ i]
    rw [hSeam,show t₀ i - s i = w by simp [t₀],← hTime]
    rfl

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
