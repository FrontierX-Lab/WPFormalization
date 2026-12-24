import Papers.WP.Proof.Local.DisjointCarriers.ReferenceFixedSewingPhase
import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceLengthRegluing
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphSeamIncidence
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCoincidentPhysicalSlide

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

/-- The same fixed vertex words and axis frames give a continuous graph
of groups over every real phase. -/
def referenceFixedPhaseContinuousAlgebra (q₁ : Fin D.components → C((Fin r → ℝ), PSL2)) :
    GraphSeam.Algebra (Fin D.components) (Fin r × Fin 2) (C((Fin r → ℝ), PSL2)) :=
  continuousReferenceLengthAlgebra (x := fun _ => x) (ρ := fun _ => ρ)
    (τ := id) (F.withPhysicalPhase hPrim)
    (fun _ _ => continuous_const) (F.continuous_withPhysicalPhase_motion hPrim)
    (fun e => F.sign e.1 e.2) (fun _ _ => rfl) q₁

variable (hPaths : ∀ a b, ∃ w : Word (referenceFixedPhaseContinuousAlgebra F hPrim q) a b,
  w.eval = 1)

include root hPaths in
/-- Evaluate the same marked words at the two actual fixed-length phases. -/
def referenceFixedPhaseGraphBetween (s t : Fin r → ℝ) :
    generated ((F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s)) ≃*
      generated ((F.withPhysicalPhase hPrim t).nativeAlgebra (fun c => q c t)) :=
  referenceLengthGraphBetween (x := fun _ => x) (ρ := fun _ => ρ)
    (τ := id) (F.withPhysicalPhase hPrim)
    (fun _ _ => continuous_const) (F.continuous_withPhysicalPhase_motion hPrim)
    (fun e => F.sign e.1 e.2) (fun _ _ => rfl) q root hPaths s t

local notation "Btw" => (referenceFixedPhaseGraphBetween F hPrim q root hPaths)

set_option maxHeartbeats 340000 in
-- Bound elaboration of the same dependent group expressions.
/-- The same original marked deck word on a placed vertex is conjugated
by the change of its literal placement. -/
theorem reference_fixed_phase_vertex_readout (s t : (Fin r → ℝ)) (c : Fin D.components)
    (g : (((F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s))).group c) :
    (Btw s t (vertexInGenerated c g) : PSL2) =
      (q c t * (q c s)⁻¹) * (g : PSL2) * (q c t * (q c s)⁻¹)⁻¹ := by
  obtain ⟨y,⟨d,rfl⟩,hd⟩ := Subgroup.mem_map.mp g.property
  have hg : g = ⟨q c s * (ρ c).val.hom d * (q c s)⁻¹,⟨_,⟨d,rfl⟩,rfl⟩⟩ :=
    Subtype.ext hd.symm
  have he := referenceLengthGraphBetween_vertex (fun s => (F.withPhysicalPhase hPrim s))
    (fun _ _ => continuous_const) (F.continuous_withPhysicalPhase_motion hPrim)
    (fun e : Fin r × Fin 2 => F.sign e.1 e.2) (fun _ _ => rfl) q root hPaths s t c d
  rw [hg]
  change (Btw s t (vertexInGenerated c _) : PSL2) = _
  rw [referenceFixedPhaseGraphBetween,he]
  change q c t * (ρ c).val.hom d * (q c t)⁻¹ =
    (q c t * (q c s)⁻¹) * (q c s * (ρ c).val.hom d * (q c s)⁻¹) *
      (q c t * (q c s)⁻¹)⁻¹
  group

/-- A phase change transports the actual designated forward seam to the
same original edge word in the developed target group. -/
theorem reference_fixed_phase_forward_readout (s t : (Fin r → ℝ)) (i : Fin r) :
    (Btw s t (seamInGenerated
      (A := (F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s)) (i, 1)) : PSL2) =
      (F.withPhysicalPhase hPrim t).forward (fun c => q c t) i :=
  referenceLengthGraphBetween_seam (fun s => (F.withPhysicalPhase hPrim s))
    (fun _ _ => continuous_const) (F.continuous_withPhysicalPhase_motion hPrim)
    (fun e : Fin r × Fin 2 => F.sign e.1 e.2) (fun _ _ => rfl) q root hPaths s t (i, 1)

variable (s : (Fin r → ℝ)) (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
  (hDeck : Deck Γ = generated ((F.withPhysicalPhase hPrim s).nativeAlgebra (fun c => q c s)))

set_option maxHeartbeats 340000 in
-- Bound elaboration of the same dependent group expressions.
include hPaths in
/-- A chosen original wall in the starting parent has the original
physical frame and the literal above and below chambers. -/
theorem reference_fixed_phase_initial_edge
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) (fun c => q c s) i)
    (hAxis : ∀ i, range (cut i).axis =
      (F.withPhysicalPhase hPrim s).placedAxis (fun c => q c s) (i, 1))
    (i : Fin r) (d : Deck Γ) :
    let seam := ((F.withPhysicalPhase hPrim s)).forwardParentDeck (fun c => q c s) Γ hDeck i
    let W := originalLiftedWall Γ cut i 1
    seam • C (D.edgeVertex (i, 0)) ≠ C (D.edgeVertex (i, 1)) ∧
      W.val ⊆ frontier (componentRegion Γ cut (seam • C (D.edgeVertex (i, 0)))) ∧
      W.val ⊆ frontier (componentRegion Γ cut (C (D.edgeVertex (i, 1)))) ∧
      (moveWall Γ cut d W).val = (originalLiftedWall Γ cut i d).val ∧
      ∃ Q₀ : SL(2, ℝ), W.val = range (conjugateAxis Q₀) ∧
        ∀ w : ℝ, physicalAxisTranslation Q₀ w =
          q (D.edgeVertex (i, 1)) s * physicalAxisTranslation (F.frame i 1) w *
            (q (D.edgeVertex (i, 1)) s)⁻¹ := by
  have hAt := continuous_reference_length_identity_paths (fun s => (F.withPhysicalPhase hPrim s))
    (fun _ _ => continuous_const) (F.continuous_withPhysicalPhase_motion hPrim)
    (fun e : Fin r × Fin 2 => F.sign e.1 e.2) (fun _ _ => rfl) q hPaths s
  let W := originalLiftedWall Γ cut i 1
  have hW : W.val = range (cut i).axis := by
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range (cut i).axis = _
    simp only [Subgroup.coe_one,one_smul,image_id']
  have hMoved : (moveWall Γ cut d W).val = (originalLiftedWall Γ cut i d).val := by
    change (fun z : ℍ => (d : PSL2) • z) '' W.val = _
    rw [hW]
    rfl
  obtain ⟨hn,h₀,h₁,_⟩ := (F.withPhysicalPhase hPrim s).forward_cut_chambers_adjacent
    (fun c => q c s) Γ cut hDeck hAt hAxis C hCh i
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective (q (D.edgeVertex (i, 1)) s)
  have hB' : project B = q (D.edgeVertex (i, 1)) s := hB
  let Q₀ := B * F.frame i 1
  have hFrame : W.val = range (conjugateAxis Q₀) := by
    rw [hW,hAxis,placedAxis,←range_comp]
    apply congrArg range
    funext z
    change q (D.edgeVertex (i, 1)) s • (F.frame i 1 • axis z) = (B * F.frame i 1) • axis z
    rw [←hB',mul_smul]
    rfl
  exact ⟨hn,hW.symm ▸ h₀,hW.symm ▸ h₁,hMoved,Q₀,hFrame,
    fun w => by rw [physical_slide_conjugate_frame,hB']⟩

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
