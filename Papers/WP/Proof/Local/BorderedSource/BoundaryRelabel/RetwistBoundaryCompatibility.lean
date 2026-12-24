import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedGraphPhysicalRetwist
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphAxes

/-! The real phase prescribed on the two seam collars matches the actual
old and new directed sewing transformations on the entire lifted wall. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.Geometry.HyperbolicModel.Axial

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ)
  (q₀ q₁ : Fin D.components → PSL2) (u : Fin r → ℝ)
  (M : Fin D.components → ℍ → ℍ)

local notation "v₀" e => D.edgeVertex (e,0)
local notation "v₁" e => D.edgeVertex (e,1)

/-- Keeping the first physical side fixed and shifting the second by the
full real twist intertwines both original forward seam maps, even when
the two directed boundary sides belong to one downstairs piece. -/
theorem physicalRetwist_boundary_compatibility (e : Fin r)
    (h₀ : ∀ t : ℝ, M (v₀ e) (q₀ (v₀ e) • conjugateAxis (F.frame e 0) t) =
      q₁ (v₀ e) • conjugateAxis (F.frame e 0) t)
    (h₁ : ∀ t : ℝ, M (v₁ e) (q₀ (v₁ e) • conjugateAxis (F.frame e 1) t) =
      q₁ (v₁ e) • conjugateAxis (F.frame e 1) (t+u e)) :
    ∀ z ∈ F.placedAxis q₀ (e,0),
      M (v₁ e) (F.forward q₀ e • z) =
        (F.physicalRetwist u).forward q₁ e • M (v₀ e) z := by
  rintro z ⟨_,⟨t,rfl⟩,rfl⟩
  have hOld : F.forward q₀ e • (q₀ (v₀ e) • conjugateAxis (F.frame e 0) t) =
      q₀ (v₁ e) • conjugateAxis (F.frame e 1) (τ e-t) := by
    simp only [forward,mul_smul,inv_smul_smul,F.twist]
  have hNew : (F.physicalRetwist u).forward q₁ e • (q₁ (v₀ e) • conjugateAxis (F.frame e 0) t) =
      q₁ (v₁ e) • conjugateAxis (F.frame e 1) (τ e + u e - t) := by
    have h := (F.physicalRetwist u).twist e t
    change (F.physicalRetwist u).motion e • conjugateAxis (F.frame e 0) t =
      conjugateAxis (F.frame e 1) (τ e + u e - t) at h
    simp only [forward,mul_smul,inv_smul_smul,h]
  change M (v₁ e) (F.forward q₀ e • (q₀ (v₀ e) • conjugateAxis (F.frame e 0) t)) =
    (F.physicalRetwist u).forward q₁ e • M (v₀ e) (q₀ (v₀ e) • conjugateAxis (F.frame e 0) t)
  rw [hOld,h₀,h₁,hNew]
  congr 2
  ring

#print axioms physicalRetwist_boundary_compatibility

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
