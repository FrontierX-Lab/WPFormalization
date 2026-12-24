import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutGraphGeneration
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCoincidentPhysicalSlide

/-! A selected genuine tree seam gives the exact dividing physical
twist after returning its two original marked shores to the original base. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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
  {a : PSLAxis R.val} (D : CutSides a)
  (Γ : SurfaceGroup) {m : ℕ} (A : Fin m → PSLAxis Γ)
  (f : Deck R.val →* Deck Γ) (hBase : ∀ d, (f d : PSL2) = rho.val.hom d)

local notation "V" => Vertex Γ A
local notation "G" => Deck Γ
local notation "U[" c "]" => CutTree.componentRegion Γ A c
local notation "K[" c "]" => CutTree.componentStabilizer Γ A c

include hBase in
/-- Once the original marked shores and selected tree edge agree,
the family realizes every original dividing physical time. -/
theorem original_tree_geometric_retwist_realizes_dividing
    (hA : IsSimpleCut Γ A) (c₀ c₁ u v : V) (d : G) (L₀ : LiftedWall Γ A)
    (hne : c₀ ≠ c₁) (h₀ : L₀.val ⊆ frontier U[c₀]) (h₁ : L₀.val ⊆ frontier U[c₁])
    (hUV : u ≠ v) (hU : (moveWall Γ A d L₀).val ⊆ frontier U[u])
    (hV : (moveWall Γ A d L₀).val ⊆ frontier U[v])
    (hLeft : ∀ g : componentStabilizer a D.left, f g.val ∈ K[u])
    (hRight : ∀ g : componentStabilizer a D.right, f g.val ∈ K[v])
    (Q P₀ : SL(2,ℝ)) (hNorm : NormalizesImageAxis rho.val a.deck P₀)
    (hFrame : L₀.val = range (conjugateAxis Q))
    (hOld : (moveWall Γ A d L₀).val = range (conjugateAxis P₀))
    (hFamily : ∀ (s : ℝ), ∃ (Λ : SurfaceGroup) (E : Deck Γ ≃* Deck Λ) (l r : PSL2),
      BorderedWP.MixedAdmissible P L ⟨(Deck Λ).subtype.comp (E.toMonoidHom.comp f)⟩ ∧
      (∀ z : K[c₀], (E z.val : PSL2) = l * (z.val : PSL2) * l⁻¹) ∧
      (∀ z : K[c₁], (E z.val : PSL2) = r * (z.val : PSL2) * r⁻¹) ∧
      l = r * physicalAxisTranslation Q s)
    (t : ℝ) :
    ∃ tau : BorderedWP.MarkedRepresentation P L, SeparatingTwistRelation D rho.val tau.val P₀ t := by
  have hA₀ := moveWall_frontier Γ A d L₀ h₀
  have hA₁ := moveWall_frontier Γ A d L₀ h₁
  have hD : d • c₀ ≠ d • c₁ := fun h => hne ((componentAction Γ A d).injective h)
  have hPairs := same_wall_neighbor_pairs Γ A hA _ hUV hD hU hV hA₀ hA₁
  have hOrient : ∃ reverse : Bool, u = d • (if reverse then c₁ else c₀) ∧
      v = d • (if reverse then c₀ else c₁) := by
    rcases hPairs with ⟨hU,hV⟩ | ⟨hU,hV⟩
    · exact ⟨false,hU,hV⟩
    · exact ⟨true,hU,hV⟩
  obtain ⟨reverse,hu,hv⟩ := hOrient
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective (d : PSL2)
  have hB' : project B = (d : PSL2) := hB
  have hAxis : range (conjugateAxis (B*Q)) = range (conjugateAxis P₀) := by
    rw [←hOld]
    change range (conjugateAxis (B*Q)) = (fun z : ℍ => (d : PSL2) • z) '' L₀.val
    rw [hFrame,←range_comp,←hB']
    apply congrArg range
    funext z
    exact mul_smul B Q (axis z)
  obtain ⟨ε,_,hTime⟩ := original_coincident_frames_signed_physical_slide P₀ (B*Q) hAxis.symm
  let s : ℝ := if reverse then ε*t else -(ε*t)
  obtain ⟨Λ,E,l,r,hMixed,hL,hR,hLR⟩ := hFamily s
  let β₀ := if reverse then r else l
  let β₁ := if reverse then l else r
  have hShore (x : V) (z : G) (hz : z ∈ K[d • x]) : d⁻¹ * z * d ∈ K[x] := by
    change z • (d • x) = d • x at hz
    change (d⁻¹ * z * d) • x = x
    rw [mul_smul,mul_smul,hz,inv_smul_smul]
  have hZ₀ (g : componentStabilizer a D.left) : d⁻¹ * f g.val * d ∈ K[if reverse then c₁ else c₀] := by
    apply hShore
    rw [←hu]
    exact hLeft g
  have hZ₁ (g : componentStabilizer a D.right) : d⁻¹ * f g.val * d ∈ K[if reverse then c₀ else c₁] := by
    apply hShore
    rw [←hv]
    exact hRight g
  have hE₀ (z : G) (hz : z ∈ K[if reverse then c₁ else c₀]) :
      (E z : PSL2) = β₀ * (z : PSL2) * β₀⁻¹ := by
    cases reverse
    · exact hL ⟨z,hz⟩
    · exact hR ⟨z,hz⟩
  have hE₁ (z : G) (hz : z ∈ K[if reverse then c₀ else c₁]) :
      (E z : PSL2) = β₁ * (z : PSL2) * β₁⁻¹ := by
    cases reverse
    · exact hR ⟨z,hz⟩
    · exact hL ⟨z,hz⟩
  have hβ : (d : PSL2) * (β₀⁻¹ * β₁) * (d : PSL2)⁻¹ = physicalAxisTranslation P₀ t := by
    have hδ : β₀⁻¹ * β₁ = physicalAxisTranslation Q (ε*t) := by
      cases reverse
      · change l⁻¹*r = _
        rw [hLR,mul_inv_rev,inv_mul_cancel_right,←physical_slide_inverse_time]
        simp only [s,Bool.false_eq_true,ite_false,neg_neg]
      · change r⁻¹*l = _
        rw [hLR,←mul_assoc,inv_mul_cancel,one_mul]
        rfl
    rw [hδ,←hB',←physical_slide_conjugate_frame,hTime]
  let σ : Representation R := ⟨(Deck Λ).subtype.comp (E.toMonoidHom.comp f)⟩
  let γ := (d : PSL2) * β₀⁻¹ * (E d : PSL2)⁻¹
  obtain ⟨tau,_,hTau⟩ := original_bordered_postconjugated_representative
    (⟨σ,hMixed⟩ : BorderedWP.MarkedRepresentation P L) γ
  have hEval (g : Deck R.val) :
      tau.val.hom g = (d : PSL2) * β₀⁻¹ * (E (d⁻¹ * f g * d) : PSL2) * β₀ * (d : PSL2)⁻¹ := by
    rw [hTau]
    change γ * (E (f g) : PSL2) * γ⁻¹ = _
    simp only [γ,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hBase' (g : Deck R.val) :
      rho.val.hom g = (d : PSL2) * (↑(d⁻¹*f g*d) : PSL2) * (d : PSL2)⁻¹ := by
    rw [←hBase]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    group
  refine ⟨tau,hNorm,fun g => ?_,fun g => ?_⟩
  · rw [hEval,hE₀ _ (hZ₀ g),hBase']
    group
  · rw [hEval,hE₁ _ (hZ₁ g),hBase',←hβ]
    group

#print axioms original_tree_geometric_retwist_realizes_dividing

end WP.V5.BoundaryRelabelProposal
