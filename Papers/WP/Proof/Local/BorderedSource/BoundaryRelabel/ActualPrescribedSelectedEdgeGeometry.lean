import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutGraphGeneration
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCoincidentPhysicalSlide
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphSeamIncidence
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedContinuousRetwistAlgebra

/-! The prescribed inverse family chooses one literal original loop or
tree edge with its full physical wall, coframing and adjacent pieces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.GenuineChildCut
open WP.V5.BoundaryRelabelProposal WP.RandomGeometry.PlanarCut GraphSeam
open WP.Geometry.HyperbolicModel.Axial
open WP.V5.RootedHolonomy.PositiveFrame (project)

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → C(Fin r → ℝ,PSL2))
  (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)
  (s : Fin r → ℝ) (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)

local notation "Q[" s "]" => (fun c => q c s)
local notation "F[" s "]" => (F.physicalRetwist s)
local notation "J[" s "]" => ((F[s]).nativeAlgebra Q[s])
local notation "a[" i "]" => D.edgeVertex (i,0)
local notation "b[" i "]" => D.edgeVertex (i,1)

include hPaths in
/-- The exact initial placed wall and both actual incident shores, with
the framed real shift expressed in original PSL coordinates. -/
theorem actual_prescribed_initial_named_edge_sides
    (hDeck : Deck Γ = generated J[s]) (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) Q[s] i)
    (hAxis : ∀ i, range (cut i).axis = (F[s]).placedAxis Q[s] (i,1))
    (i : Fin r) (d : Deck Γ) :
    let seam := (F[s]).forwardParentDeck Q[s] Γ hDeck i
    let L₀ := originalLiftedWall Γ cut i 1
    seam • C a[i] ≠ C b[i] ∧
    L₀.val ⊆ frontier (componentRegion Γ cut (seam • C a[i])) ∧
    L₀.val ⊆ frontier (componentRegion Γ cut (C b[i])) ∧
    (moveWall Γ cut d L₀).val = (originalLiftedWall Γ cut i d).val ∧
    ∃ Q₀ : SL(2,ℝ), L₀.val = range (conjugateAxis Q₀) ∧
      ∀ w : ℝ, physicalAxisTranslation Q₀ w =
        q b[i] s * physicalAxisTranslation (F.frame i 1) w * (q b[i] s)⁻¹ := by
  have hAt (p : Fin D.components) (q' : Fin D.components) : ∃ u : Word J[s] p q', u.eval = 1 := by
    obtain ⟨u,hu⟩ := hPaths p q'
    refine ⟨F.continuousRetwistWordAt q s u,?_⟩
    rw [continuousRetwistWordAt_eval,hu,map_one]
  let seam := (F[s]).forwardParentDeck Q[s] Γ hDeck i
  let L₀ := originalLiftedWall Γ cut i 1
  have hL₀ : L₀.val = range (cut i).axis := by
    change (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range (cut i).axis = _
    simp only [Subgroup.coe_one,one_smul,image_id']
  have hL₁ : (moveWall Γ cut d L₀).val = (originalLiftedWall Γ cut i d).val := by
    change (fun z : ℍ => (d : PSL2) • z) '' L₀.val = _
    rw [hL₀]
    rfl
  obtain ⟨hn,h₀,h₁,_⟩ := (F[s]).forward_cut_chambers_adjacent Q[s] Γ cut hDeck hAt hAxis C hCh i
  change seam • C a[i] ≠ C b[i] at hn
  change range (cut i).axis ⊆ frontier (componentRegion Γ cut (seam • C a[i])) at h₀
  change range (cut i).axis ⊆ frontier (componentRegion Γ cut (C b[i])) at h₁
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective (q b[i] s)
  have hB' : project B = q b[i] s := hB
  let Q₀ := B * F.frame i 1
  have hFrame : L₀.val = range (conjugateAxis Q₀) := by
    rw [hL₀,hAxis,placedAxis,←range_comp]
    apply congrArg range
    funext z
    change q b[i] s • (F.frame i 1 • axis z) = (B * F.frame i 1) • axis z
    rw [←hB',mul_smul]
    rfl
  exact ⟨hn,hL₀.symm ▸ h₀,hL₀.symm ▸ h₁,hL₁,Q₀,hFrame,fun w => by rw [physical_slide_conjugate_frame,hB']⟩

#print axioms actual_prescribed_initial_named_edge_sides

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
