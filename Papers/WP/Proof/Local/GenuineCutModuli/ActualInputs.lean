import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Papers.WP.Proof.Critical.TrueCutRecording.CutIntegrationTarget
import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceSlots

/-! Literal actual ordered cuts filtered by THEIR own descriptor. No weak
orbit family is used and no arbitrary raw selector is declared measurable. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.GenuineChildCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {g n : ℕ}
local instance actualInputDiscrete (X : G.Moduli g n (fun _=>0)) :
    DiscreteTopology (CoherentLift.chosenSourceLift (A.model g n X).surface).group := CoherentLift.source_lift_discrete (A.model g n X).surface (CoherentLift.chosenSourceLift (A.model g n X).surface)
local instance actualInputFree (X : G.Moduli g n (fun _=>0)) :
    IsCancelSMul (CoherentLift.chosenSourceLift (A.model g n X).surface).group ℍ := CoherentLift.source_lift_free (A.model g n X).surface (CoherentLift.chosenSourceLift (A.model g n X).surface)

section AtLift

variable (lift : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
  (labels : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (lift X).group)
  {r : ℕ} (D : MulticurveCutData n r) (W : ℝ)

/-- The original geometric cut incidence, with its actual lift displayed. -/
def ActualPointAtLift := Σ X : G.Moduli g n (fun _ => 0),
  {σ : Window (A.model g n X) r W // Nonempty (MulticurveCutData.Isomorphism
    (descriptor (A.model g n X) (hcA g n X) (lift X) (labels X) σ) D)}

def actualDescriptorAtLift (p : ActualPointAtLift A hcA lift labels D W) : MulticurveCutData n r :=
  descriptor (A.model g n p.1) (hcA g n p.1) (lift p.1) (labels p.1) p.2.val

def actualPieceAtLift (p : ActualPointAtLift A hcA lift labels D W)
    (c : Fin (actualDescriptorAtLift A hcA lift labels D W p).components) :
    IntrinsicPiece (A.model g n p.1) :=
  piece (A.model g n p.1) (hcA g n p.1) (lift p.1) (labels p.1) p.2.val c

def actualLengthsAtLift (p : ActualPointAtLift A hcA lift labels D W) : PositiveLengths r :=
  ⟨fun i => (A.model g n p.1).curves.length (p.2.val.val i),
    fun _ => ((A.model g n p.1).curves.representative _).period_pos⟩

end AtLift

variable (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (CoherentLift.chosenSourceLift (A.model g n X).surface).group)
  {r : ℕ} (D : MulticurveCutData n r) (W : ℝ)

/-- Each actual tuple is counted ONCE. An isomorphism exists, but its finite
multiplicity is not added to the tuple sum. No measurable-space instance here. -/
def ActualPoint := Σ X : G.Moduli g n (fun _=>0),
  {σ : Window (A.model g n X) r W // Nonempty (MulticurveCutData.Isomorphism
    (descriptor (A.model g n X) (hcA g n X) (CoherentLift.chosenSourceLift (A.model g n X).surface) (β X) σ) D)}

def actualDescriptor (p : ActualPoint A hcA β D W) : MulticurveCutData n r :=
  descriptor (A.model g n p.1) (hcA g n p.1) (CoherentLift.chosenSourceLift (A.model g n p.1).surface) (β p.1) p.2.val

def actualPiece (p : ActualPoint A hcA β D W)
    (c : Fin (actualDescriptor A hcA β D W p).components) : IntrinsicPiece (A.model g n p.1) :=
  piece (A.model g n p.1) (hcA g n p.1) (CoherentLift.chosenSourceLift (A.model g n p.1).surface) (β p.1) p.2.val c

def actualLengths (p : ActualPoint A hcA β D W) : PositiveLengths r :=
  ⟨fun i => (A.model g n p.1).curves.length (p.2.val.val i),
    fun _i => ((A.model g n p.1).curves.representative _).period_pos⟩

variable {B : SourceBundle A hcA} (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The derived moduli-valued parameter for a GIVEN full physical family.
It is not asserted measurable; invariant sums are the eventual conclusions. -/
def decode
    (F : ∀p : ActualPoint A hcA β D W,
      PieceTuple (G := G) D (actualLengths A hcA β D W p).val)
    (p : ActualPoint A hcA β D W) : CutModuli (W0 := W0) (D := D) S st :=
  ⟨actualLengths A hcA β D W p, F p⟩

/-- Actual original tuples, not abstract T.orbitMem or a free catalogue.
No root selection, j/R test, recording multiplicity or paper cutoff enters. -/
def trueShapeSum
    (F : ∀p : ActualPoint A hcA β D W,
      PieceTuple (G := G) D (actualLengths A hcA β D W p).val)
    (Ψ : CutModuli (W0 := W0) (D := D) S st → ℝ≥0∞)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ := by
  classical
  exact ∑'σ : Window (A.model g n X) r W,
    if h : Nonempty (MulticurveCutData.Isomorphism
      (descriptor (A.model g n X) (hcA g n X) (CoherentLift.chosenSourceLift (A.model g n X).surface) (β X) σ) D)
    then Ψ (decode A hcA β D W W0 S st F ⟨X,σ,h⟩) else 0

end WP.V5.GenuineChildCut
