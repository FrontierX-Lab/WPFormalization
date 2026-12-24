import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualLoopStableWordReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalGeometricHNNRetwistWord
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCoincidentPhysicalSlide

/-! Realize each original marked HNN deformation from its active
genuine loop and the same continuous mixed marked representation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.Axial
open WP.V5.RootedHolonomy.PositiveFrame (project)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (rho : BorderedWP.MarkedRepresentation P L)
  {a : PSLAxis R.val} {D : CutSides a} (S : NonseparatingSides D)
  (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ)
  (f : Deck R.val →* Deck Γ) (hBase : ∀ d, (f d : PSL2) = rho.val.hom d)

local notation "V" => Vertex Γ A
local notation "G" => Deck Γ
local notation "U[" c "]" => CutTree.componentRegion Γ A c
local notation "K[" c "]" => CutTree.componentStabilizer Γ A c

include hBase in
/-- Once the actual marked shores and the genuine initial loop agree,
the arbitrary real graph parameter gives the exact frozen HNN time. -/
theorem original_loop_geometric_retwist_realizes_HNN
    (hA : IsSimpleCut Γ A) (c u v : V) (seam d : G) (L₀ : LiftedWall Γ A)
    (hne : c ≠ seam • c) (hC : L₀.val ⊆ frontier U[c]) (hS : L₀.val ⊆ frontier U[seam • c])
    (hUV : u ≠ v) (hU : (moveWall Γ A d L₀).val ⊆ frontier U[u])
    (hV : (moveWall Γ A d L₀).val ⊆ frontier U[v])
    (hLeft : ∀ g : componentStabilizer a D.left, f g.val ∈ K[u])
    (hStable : f S.stableLetter • u = v)
    (Q P₀ : SL(2,ℝ)) (hNorm : NormalizesImageAxis rho.val a.deck P₀)
    (hFrame : L₀.val = range (conjugateAxis Q))
    (hOld : (moveWall Γ A d L₀).val = range (conjugateAxis P₀))
    (hFamily : ∀ (s : ℝ), ∃ (Λ : SurfaceGroup) (E : Deck Γ ≃* Deck Λ),
      BorderedWP.MixedAdmissible P L ⟨(Deck Λ).subtype.comp (E.toMonoidHom.comp f)⟩ ∧
      (∀ z : K[c], (E z.val : PSL2) = (z.val : PSL2)) ∧
      (E seam : PSL2) = physicalAxisTranslation Q s * (seam : PSL2))
    (t : ℝ) :
    ∃ tau : BorderedWP.MarkedRepresentation P L, NonseparatingTwistRelation S rho.val tau.val P₀ t := by
  obtain ⟨k,rev,_,hWall,hK,hCoset⟩ :=
    original_loop_stable_word_of_adjacent_wall Γ A hA c seam d L₀ hne hC hS u v hUV hU hV
  let k' : G := if rev then k * seam⁻¹ else k
  have hWall' : (moveWall Γ A k' L₀).val = range (conjugateAxis P₀) := by
    have he : moveWall Γ A k' L₀ = moveWall Γ A d L₀ := by
      cases rev <;> simpa only [k',Bool.false_eq_true,ite_false,ite_true] using hWall
    rw [he,hOld]
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective (k' : PSL2)
  have hB' : project B = (k' : PSL2) := hB
  have hLine : range (conjugateAxis (B*Q)) = range (conjugateAxis P₀) := by
    rw [←hWall']
    change range (conjugateAxis (B*Q)) = (fun z : ℍ => (k' : PSL2) • z) '' L₀.val
    rw [hFrame,←range_comp,←hB']
    apply congrArg range
    funext z
    change (B*Q) • axis z = B • (Q • axis z)
    exact mul_smul B Q (axis z)
  obtain ⟨ε,_,hTime⟩ := original_coincident_frames_signed_physical_slide P₀ (B*Q) hLine.symm
  let s : ℝ := if rev then -(ε*t) else ε*t
  obtain ⟨Λ,E,hMixed,hFix,hStep⟩ := hFamily s
  have hConj (u : ℝ) :
      (k' : PSL2) * physicalAxisTranslation Q u * (k' : PSL2)⁻¹ = physicalAxisTranslation (B*Q) u := by
    rw [physical_slide_conjugate_frame,hB']
  have hSide (z : componentStabilizer a D.left) : k⁻¹ * f z.val * k ∈ K[c] :=
    hK (f z.val) (hLeft z)
  have hRep := original_geometric_retwist_is_HNN_of_native_stable_word rho S f E hBase
    K[c] k seam (physicalAxisTranslation Q s) hFix hStep hSide hMixed P₀ t hNorm
  apply hRep
  have hWord := hCoset (f S.stableLetter) hStable
  cases rev
  · refine Or.inl ⟨hWord,?_⟩
    exact (hConj s).trans (hTime t)
  · refine Or.inr ⟨hWord,?_⟩
    rw [←physical_slide_inverse_time]
    calc
      _ = (k' : PSL2) * physicalAxisTranslation Q (-s) * (k' : PSL2)⁻¹ := by
        change (k : PSL2) * (seam : PSL2)⁻¹ * physicalAxisTranslation Q (-s) * (seam : PSL2) * (k : PSL2)⁻¹ =
          ((k : PSL2)*(seam : PSL2)⁻¹) * physicalAxisTranslation Q (-s) * ((k : PSL2)*(seam : PSL2)⁻¹)⁻¹
        group
      _ = _ := by
        rw [hConj,show -s = ε*t by simp [s]]
        exact hTime t

#print axioms original_loop_geometric_retwist_realizes_HNN

end WP.V5.BoundaryRelabelProposal
