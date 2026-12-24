import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedRetwistEffectiveWordReadout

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

variable (s : Fin r → ℝ)

/-- The exact materialized deck group of each phase, together with
mixed admissibility for the unchanged reference marking. -/
def original_retwist_mixed_admissible (Γ : SurfaceGroup)
    (hΓ : Deck Γ = generated J[s]) {R : CofiniteSurfaceGroup} {n₀ : ℕ}
    (P : PeripheralSystem R.val n₀) (L : Fin n₀ → ℝ) (f : Deck R.val →* Deck Γ) : Prop :=
  ∀ t : Fin r → ℝ, ∃ (Λ : SurfaceGroup) (hΛ : Deck Λ = generated J[t]),
    BorderedWP.MixedAdmissible (R := R) P L
      (F.original_retwist_marked_representation q root hPaths s t Γ Λ hΓ hΛ (R := R) f)

#print axioms original_retwist_mixed_admissible

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
