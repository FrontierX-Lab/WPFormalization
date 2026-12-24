import Papers.WP.Proof.Critical.TrueCutRecording.Finite
import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! UNINHABITED proposal only: the minimal ordinary genuine-shape length
cutting identity needed after the OWN recording reduction. No theorem,
instance, admission or use of this target as a proof hypothesis is supplied. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.TrueCutRecording
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {g n : ℕ}
local notation "B" X:max => A.model g n X
local notation "l" X:max => CoherentLift.chosenSourceLift (BorderedGeometry.surface (B X))
local instance (X : G.Moduli g n (fun _=>0)) : DiscreteTopology (l X).group :=
  CoherentLift.source_lift_discrete (B X).surface (l X)
local instance (X : G.Moduli g n (fun _=>0)) : IsCancelSMul (l X).group ℍ :=
  CoherentLift.source_lift_free (B X).surface (l X)

/-- Fixed original Source9 labels, tested INSIDE the actual ambient PSL deck
group up to conjugacy/inversion. Arbitrary X-dependent cusp permutations do
not satisfy this condition merely because their cardinality is n. -/
def SourceLabelsAgree
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (l X).group)
    {S : SourceBundle A hcA} (W0 : ClassicalWPSource S)
    (hg : WP.Stable g n) : Prop :=
  ∀X j,∃q : sourceDeck (B X).surface,
    let a : PSL2:=((l X).equivalence (cuspClassPrimitive (l X).group (β X j)).val).val
    let b : PSL2:=((W0.typeData g n hg).sourceCusps X).peripheral.generator j
    a=q.val*b*q.val⁻¹ ∨ a=q.val*b⁻¹*q.val⁻¹

/-- Actual ordered simple-disjoint tuples, filtered by THEIR constructed
descriptor. Edge and original cusp labels are fixed by Isomorphism; only
component names and the two sides of each ordered edge may change. -/
def trueShapeLengthSum
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (l X).group)
    {r : ℕ} (D0 : MulticurveCutData n r) (W : ℝ)
    (F : (Fin r→ℝ)→ℝ≥0∞) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑'σ : Window (B X) r W,
    if Nonempty (MulticurveCutData.Isomorphism
      (descriptor (B X) (hcA g n X) (l X) (β X) σ) D0)
    then F (fun e=>(B X).curves.length (σ.val e)) else 0

/-- Exact unbundled TYPE for source review, NOT an asserted classical result.
All nonnegative Borel length tests are retained, without boundedness or an
integrability restriction. The original unnormalized WP measure is fixed;
the RHS is its full-orbifold child volume product and one physical Jacobian
per ordered edge. No extra intact-torus half, probability or second volume
factor is inserted. r=0 and every physical box W are included. -/
def GenuineLengthCutIntegrationTarget
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (l X).group)
    {S : SourceBundle A hcA}
    (W0 : ClassicalWPSource S) (_Slices : ClassicalBorderedSlices W0)
    (hg : WP.Stable g n) : Prop :=
  SourceLabelsAgree A hcA β W0 hg → (g,n)≠(1,1) → (g,n)≠(2,0) →
  ∀(r : ℕ) (D0 : MulticurveCutData n r),
    (∀c,WP.Stable (D0.genus c) (D0.boundaryCount c)) →
    D0.ConnectedWithin Finset.univ →
    (∑c,D0.genus c)+r+1=g+D0.components →
    ∀(W : ℝ) (F : (Fin r→ℝ)→ℝ≥0∞),Measurable F →
    Measurable (trueShapeLengthSum A hcA β D0 W F) ∧
    (∫⁻X,trueShapeLengthSum A hcA β D0 W F X ∂G.wpMeasure g n (fun _=>0))=
      (D0.orientationStabilizerIndex:ℝ≥0∞)⁻¹*
        ∫⁻x in {x : Fin r→ℝ | ∀e,0<x e ∧ x e≤W},
          F x*ENNReal.ofReal (D0.volumeProduct G x)*∏e,ENNReal.ofReal (x e)

end WP.V5.Stage1.TrueCutRecording
