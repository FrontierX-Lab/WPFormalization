import Papers.WP.Proof.Geometry.OriginalMarkedCut.Pants
import Papers.WP.Proof.Critical.CutMaskedRecordingCount
import Papers.WP.Proof.Combinatorics.CarrierCut.Connectivity

/-! Literal geometric cut windows and their TRUE marked components. The
descriptor is constructed from the actual cut; no weak orbit tag is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.TrueCutRecording
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Critical
variable (B : BorderedGeometry.{u,v})

/-- Original primitive classes, ordered edges and physical length cutoff. -/
abbrev Window (r : ℕ) (W : ℝ) :=
  {σ : Fin r → B.curves.Primitive // Function.Injective σ ∧
    (∀i,SimpleTrace B (σ i)) ∧
    (∀i j,i≠j → Disjoint (B.curves.trace (σ i)) (B.curves.trace (σ j))) ∧
    ∀i,B.curves.length (σ i)≤W}

variable (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable {r n : ℕ} {W : ℝ}

def nativeTuple (σ : Window B r W) : Fin r → Classes.Primitive l.group :=
  fun i => CoherentLift.primitiveEquiv B.surface hc B.curves l (σ.val i)

theorem nativeTuple_injective (σ : Window B r W) :
    Function.Injective (nativeTuple B hc l σ) :=
  (CoherentLift.primitiveEquiv B.surface hc B.curves l).injective.comp σ.property.1

theorem nativeTuple_simple (σ : Window B r W) (i : Fin r) :
    InjOn (OrbitSurface.projection l.group ∘
      (Classes.representative l.group (nativeTuple B hc l σ i)).axis)
      (Ico 0 (Classes.length l.group (nativeTuple B hc l σ i))) :=
  (PrimitiveTransport.primitiveEquiv_simpleTrace_iff B hc l (σ.val i)).mp (σ.property.2.1 i)

theorem nativeTuple_disjoint (σ : Window B r W) (i j : Fin r) (hij : i≠j) :
    Disjoint (Classes.trace l.group (nativeTuple B hc l σ i))
      (Classes.trace l.group (nativeTuple B hc l σ j)) :=
  (PrimitiveTransport.primitiveEquiv_disjoint_iff B.surface hc B.curves l _ _).mpr
    (σ.property.2.2.1 i j hij)

variable (β : Fin n ≃ ParabolicCuspClass l.group)

def descriptor (σ : Window B r W) : MulticurveCutData n r :=
  OriginalMarkedCut.cutData B hc l (nativeTuple B hc l σ)
    (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
    (nativeTuple_disjoint B hc l σ) β

def piece (σ : Window B r W) (c : Fin (descriptor B hc l β σ).components) : IntrinsicPiece B :=
  OriginalMarkedCut.pieceAt B hc l (nativeTuple B hc l σ)
    (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
    (nativeTuple_disjoint B hc l σ) β c

/-- The actual root filter excludes the genuine two-cusp/one-side type.
Both signed sides of every loop remain in the descriptor. -/
abbrev BadRoot (σ : Window B r W) (C : ℝ) :=
  {c : Fin (descriptor B hc l β σ).components //
    ((piece B hc l β σ c).model.negativeEuler:ℝ)≤C ∧
    ¬((descriptor B hc l β σ).genus c=0 ∧
      CutGraphData.cuspCount (descriptor B hc l β σ) c=2 ∧
      CutGraphData.degree (descriptor B hc l β σ) c=1)}

abbrev Record (r : ℕ) (W C : ℝ) := Σ σ : Window B r W, BadRoot B hc l β σ C

abbrev Pool (K : ℕ) (W C : ℝ) :=
  Σ r : PositiveCutSize K, Record B hc l β r.val.val W C

theorem descriptor_connected (σ : Window B r W) :
    (descriptor B hc l β σ).ConnectedWithin Finset.univ :=
  OriginalMarkedCut.cut_connected B hc l (nativeTuple B hc l σ)
    (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
    (nativeTuple_disjoint B hc l σ) β

end WP.V5.Stage1.TrueCutRecording
