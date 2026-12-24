import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousRetwistMarkedGenerators
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphSeamIncidence

/-! The original marked retwist on literal cofinite deck groups evaluates
the same based child generator and the exact named forward seam word. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → C(Fin r → ℝ,PSL2))
  (root : Fin D.components) (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)

local notation "Q[" s "]" => (fun c => q c s)
local notation "F[" s "]" => (F.physicalRetwist s)
local notation "J[" s "]" => ((F[s]).nativeAlgebra Q[s])

variable (s t : Fin r → ℝ)

/-- On one original child subgroup the full deck transport is exactly its
actual relative placement, including all nonprimitive and peripheral words. -/
theorem original_retwist_generated_vertex_word (c : Fin D.components) (g : generated J[s])
    (hg : (g : PSL2) ∈ (J[s]).group c) :
    (F.continuousRetwistBetween q root hPaths s t g : PSL2) =
      (q c t * (q c s)⁻¹) * (g : PSL2) * (q c t * (q c s)⁻¹)⁻¹ := by
  obtain ⟨a,ha,he⟩ := hg
  let d : (ρ c).val.hom.range := ⟨a,ha⟩
  have hEq : g = vertexInGenerated (A := J[s]) c ⟨q c s * a * (q c s)⁻¹,⟨a,ha,rfl⟩⟩ :=
    Subtype.ext he.symm
  have h := congrArg Subtype.val (F.continuousRetwistBetween_vertex q root hPaths s t c d)
  change (F.continuousRetwistBetween q root hPaths s t
    (vertexInGenerated (A := J[s]) c ⟨q c s*a*(q c s)⁻¹,⟨a,ha,rfl⟩⟩) : PSL2) =
    q c t * a * (q c t)⁻¹ at h
  rw [hEq,h]
  change q c t * a * (q c t)⁻¹ =
    (q c t * (q c s)⁻¹) * (q c s * a * (q c s)⁻¹) * (q c t * (q c s)⁻¹)⁻¹
  group

/-- The physical forward transition is sent to the same named exact
forward transition at the requested real parameter. -/
theorem original_retwist_generated_forward_word (i : Fin r) :
    (F.continuousRetwistBetween q root hPaths s t (seamInGenerated (A := J[s]) (i,1)) : PSL2) =
      (F[t]).forward Q[t] i := by
  rw [F.continuousRetwistBetween_seam]
  rfl

/-- Identify the fixed graph monodromy with the two literal effective
parent deck groups. -/
def original_retwist_deck_equiv (Γ Λ : SurfaceGroup)
    (hΓ : Deck Γ = generated J[s]) (hΛ : Deck Λ = generated J[t]) : Deck Γ ≃* Deck Λ :=
  (MulEquiv.subgroupCongr hΓ).trans
    ((F.continuousRetwistBetween q root hPaths s t).trans (MulEquiv.subgroupCongr hΛ.symm))

/-- Transport the marked holonomy by the actual physical deformation,
keeping the original reference group fixed. -/
def original_retwist_marked_representation (Γ Λ : SurfaceGroup)
    (hΓ : Deck Γ = generated J[s]) (hΛ : Deck Λ = generated J[t])
    {R : CofiniteSurfaceGroup} (f : Deck R.val →* Deck Γ) : Representation R :=
  let E : Deck Γ ≃* Deck Λ := F.original_retwist_deck_equiv q root hPaths s t Γ Λ hΓ hΛ
  ⟨(Deck Λ).subtype.comp (E.toMonoidHom.comp f)⟩

#print axioms original_retwist_generated_vertex_word
#print axioms original_retwist_generated_forward_word

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
