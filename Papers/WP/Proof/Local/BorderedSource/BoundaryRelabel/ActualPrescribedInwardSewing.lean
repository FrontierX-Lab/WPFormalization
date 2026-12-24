import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphFrames
import Papers.WP.Proof.Local.AnnularJointBorel.GroupFamily

/-! The literal original seam formulas give a moving graph once the
normalized inward frames on its original pairs of sides are selected. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}

variable {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c}
  {τ : Fin r → ℝ}

local notation "a[" e ";" j "]" => prescribedCuffDeck W₀ D st x ρ e j

/-- An actual inward frame remembers its signed primitive deck period.
These are the precise geometric data used by the original graph sewing. -/
structure PrescribedInwardFrames where
  frame : Fin r → Fin 2 → SL(2, ℝ)
  sign : Fin r → Fin 2 → ℤ
  sign_valid : ∀ e j, sign e j = 1 ∨ sign e j = -1
  axis_exact : ∀ e j, axisSet (a[e;j]) = range (conjugateAxis (frame e j))
  inward : ∀ e j (z : ℍ), z ∈ coreDomain (ρ (D.edgeVertex (e,j))).val.hom.range →
    0 ≤ ((frame e j)⁻¹ • z).re
  primitive : ∀ e j,
    (a[e;j]) ^ sign e j = project (frame e j * diagonal (x.val e) * (frame e j)⁻¹)

namespace PrescribedInwardFrames

variable (P : PrescribedInwardFrames (ρ := ρ))

/-- Sewing zero or any other physical real phase in the true inward
frames is one explicit matrix. The exact side and period properties hold
pointwise, with the original signed generators. -/
def graphAtPhase : PrescribedGraphFrames W₀ D st x ρ τ where
  frame := P.frame
  sign := P.sign
  motion e := oppositeSewingMotion (P.frame e 0) (P.frame e 1) (τ e)
  sign_valid := P.sign_valid
  axis_exact := P.axis_exact
  inward := P.inward
  twist e :=
    (actual_sew_in_frames_explicit (P.frame e 0) (P.frame e 1) (x.val e) (τ e)).1
  period e k := by
    rw [P.primitive,P.primitive]
    exact (actual_sew_in_frames_explicit (P.frame e 0) (P.frame e 1) (x.val e) (τ e)).2.2.2 k
  negative_crossing e :=
    (actual_sew_in_frames_explicit (P.frame e 0) (P.frame e 1) (x.val e) (τ e)).2.2.1
  positive_crossing e :=
    (actual_sew_in_frames_explicit (P.frame e 0) (P.frame e 1) (x.val e) (τ e)).2.1

end PrescribedInwardFrames

/-- The prescribed geometric edge formulas preserve continuity when
both physical inward frames and the exact phase move. -/
theorem continuous_opposite_sewing_motion {X : Type*} [TopologicalSpace X]
    {P Q : X → SL(2, ℝ)} {τ : X → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) (hτ : Continuous τ) :
    Continuous fun t => oppositeSewingMotion (P t) (Q t) (τ t) := by
  have hD := WP.V5.Local.AnnularBorel.continuous_physical_diagonal.comp hτ
  exact (QuotientGroup.continuous_mk : Continuous (project : SL(2, ℝ) → PSL2)).comp
    ((hQ.mul (hD.mul continuous_const)).mul hP.inv)

end WP.V5.Stage1.DisjointCarriers
