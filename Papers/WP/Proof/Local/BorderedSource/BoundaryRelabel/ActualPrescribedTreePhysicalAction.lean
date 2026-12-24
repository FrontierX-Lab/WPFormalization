import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTreeGeometricDividingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedSelectedEdgeGeometry
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedRetwistMixedAdmissibility
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedRetwistRawSeamComparison

/-! A single selected tree phase in the actual prescribed family gives
the original dividing twist at the correctly calibrated physical time. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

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
  (root : Fin D.components) (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)
  (s : Fin r → ℝ) (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)

local notation "a[" i "]" => D.edgeVertex (i,0)
local notation "b[" i "]" => D.edgeVertex (i,1)

variable (hDeck : Deck Γ = generated ((F.physicalRetwist s).nativeAlgebra (fun c => q c s)))
  {R : CofiniteSurfaceGroup} {n₀ : ℕ} {P : PeripheralSystem R.val n₀} {L : Fin n₀ → ℝ}
  (rho : BorderedWP.MarkedRepresentation P L) {a : PSLAxis R.val} (S₀ : CutSides a)
  (f : Deck R.val →* Deck Γ)

local notation "E[" t ";" Λ ";" hΛ "]" =>
  (F.original_retwist_deck_equiv q root hPaths s t Γ Λ hDeck hΛ)

/-- Choosing the original dividing edge in the actual labelled tree
produces the exact original dividing physical action on the mixed source. -/
theorem actual_original_prescribed_tree_gives_marked_dividing_twist
    (hSimple : IsSimpleCut Γ cut) (hBase : ∀ d, (f d : PSL2) = rho.val.hom d)
    (T : SimpleGraph (Fin D.components)) (label : T.edgeSet → Fin r)
    (hTree : ∀ e t, q b[label e] t * (F.physicalRetwist t).motion (label e) = q a[label e] t)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) (fun c => q c s) i)
    (hGroup : ∀ i, Deck (componentSurface Γ cut (C i)) = (((F.physicalRetwist s).nativeAlgebra (fun c => q c s))).group i)
    (hAxis : ∀ i, range (cut i).axis = (F.physicalRetwist s).placedAxis (fun c => q c s) (i,1))
    (e : T.edgeSet)
    (u v : Vertex Γ cut) (huv : u ≠ v) (d : Deck Γ)
    (hU : (originalLiftedWall Γ cut (label e) d).val ⊆ frontier (componentRegion Γ cut u))
    (hV : (originalLiftedWall Γ cut (label e) d).val ⊆ frontier (componentRegion Γ cut v))
    (hLeft : ∀ g : FN.componentStabilizer a S₀.left, f g.val ∈ componentStabilizer Γ cut u)
    (hRight : ∀ g : FN.componentStabilizer a S₀.right, f g.val ∈ componentStabilizer Γ cut v)
    (P₀ : SL(2,ℝ)) (hNorm : NormalizesImageAxis rho.val a.deck P₀)
    (hOld : (originalLiftedWall Γ cut (label e) d).val = range (conjugateAxis P₀))
    (hMixed : F.original_retwist_mixed_admissible q root hPaths s Γ hDeck P L f)
    (t : ℝ) :
    ∃ tau : BorderedWP.MarkedRepresentation P L, SeparatingTwistRelation S₀ rho.val tau.val P₀ t := by
  let i := label e
  let seam := (F.physicalRetwist s).forwardParentDeck (fun c => q c s) Γ hDeck i
  let L₀ := originalLiftedWall Γ cut i 1
  obtain ⟨hn,h₀,h₁,hL₁,Q₀,hFrame,hTime⟩ :=
    F.actual_prescribed_initial_named_edge_sides q hPaths s Γ cut hDeck C hCh hAxis i d
  have he : seam = 1 := by
    apply Subtype.ext
    change (F.physicalRetwist s).forward (fun c => q c s) i = 1
    rw [forward,hTree e s,mul_inv_cancel]
  change seam • C a[i] ≠ C b[i] at hn
  change L₀.val ⊆ frontier (componentRegion Γ cut (seam • C a[i])) at h₀
  rw [he,one_smul] at hn h₀
  apply original_tree_geometric_retwist_realizes_dividing rho S₀ Γ cut f hBase hSimple
    (C a[i]) (C b[i]) u v d L₀ hn h₀ h₁ huv (hL₁.symm ▸ hU) (hL₁.symm ▸ hV)
    hLeft hRight Q₀ P₀ hNorm hFrame (hL₁.trans hOld) _ t
  intro w
  classical
  let t₀ := Function.update s i (s i+w)
  unfold original_retwist_mixed_admissible at hMixed
  obtain ⟨Λ,hΛ,hM⟩ := hMixed t₀
  let l := q a[i] t₀ * (q a[i] s)⁻¹
  let r := q b[i] t₀ * (q b[i] s)⁻¹
  refine ⟨Λ,E[t₀;Λ;hΛ],l,r,hM,fun g => ?_,fun g => ?_,?_⟩
  · have hg : (g.val : PSL2) ∈ (((F.physicalRetwist s).nativeAlgebra (fun c => q c s))).group a[i] := by
      rw [←hGroup]
      exact Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩
    change (F.continuousRetwistBetween q root hPaths s t₀
      ((MulEquiv.subgroupCongr hDeck) g.val) : PSL2) = _
    simpa only [MulEquiv.subgroupCongr_apply] using F.original_retwist_generated_vertex_word q root hPaths s t₀ a[i]
      ((MulEquiv.subgroupCongr hDeck) g.val) hg
  · have hg : (g.val : PSL2) ∈ (((F.physicalRetwist s).nativeAlgebra (fun c => q c s))).group b[i] := by
      rw [←hGroup]
      exact Subgroup.mem_map.mpr ⟨g.val,g.property,rfl⟩
    change (F.continuousRetwistBetween q root hPaths s t₀
      ((MulEquiv.subgroupCongr hDeck) g.val) : PSL2) = _
    simpa only [MulEquiv.subgroupCongr_apply] using F.original_retwist_generated_vertex_word q root hPaths s t₀ b[i]
      ((MulEquiv.subgroupCongr hDeck) g.val) hg
  · have hs : t₀ i - s i = w := by simp [t₀]
    have he := F.original_retwist_tree_placement_at_seam q s t₀ T label hTree e
    change l = r * (q b[i] s * physicalAxisTranslation (F.frame i 1) (t₀ i - s i) * (q b[i] s)⁻¹) at he
    rw [hs,←hTime] at he
    exact he

#print axioms actual_original_prescribed_tree_gives_marked_dividing_twist

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
