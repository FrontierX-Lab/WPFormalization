import Papers.WP.Proof.Local.PositiveGenusStarCount.Window
import Papers.WP.Proof.Local.LabelledPositiveGenusCount.Descriptor

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveStarCount
open WP.Critical
open WP.V5.Local WP.V5.Local.Joint
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.Local.LabelledPositiveCount WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.CarrierCut WP.V5.Stage1.RootedClasses
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : WP.V5.Local.SL2Lift (sourceDeck B.surface)) {n : ℕ}
  (beta : Fin n≃ParabolicCuspClass l.group)

abbrev starDescriptor (q : StarRecord B hc l beta) :=
  recordDescriptor B hc l q.catalogue q.simple q.disjoint beta

/-- A restriction on actual records, not extra geometric structure. -/
def PositiveBound (K M : ℕ) (W : ℝ) (q : StarRecord B hc l beta) : Prop :=
  q.catalogue.card≤K ∧ q.catalogue⊆B.curves.short W ∧
  0<(starDescriptor B hc l beta q).genus q.root ∧
  (starDescriptor B hc l beta q).genus q.root≤M ∧
  CutGraphData.cuspCount (starDescriptor B hc l beta q) q.root≤M

abbrev PositiveStars (K M : ℕ) (W : ℝ) :=
  {q : StarRecord B hc l beta // PositiveBound B hc l beta K M W q}

def rawStarKey (q : StarRecord B hc l beta) : Finset B.curves.Primitive×ℕ :=
  (q.catalogue,q.root.val)

theorem rawStarKey_injective : Function.Injective (rawStarKey B hc l beta) := by
  rintro ⟨F,hF,dF,c,hcF⟩ ⟨K,hK,dK,d,hdK⟩ he
  have hFK : F=K:=congrArg Prod.fst he
  subst K
  have hcd : c=d:=Fin.ext (congrArg Prod.snd he)
  subst d
  rfl

theorem star_connected (q : StarRecord B hc l beta) (W : ℝ)
    (hShort : q.catalogue⊆B.curves.short W) :
    (starDescriptor B hc l beta q).ConnectedWithin Finset.univ :=
  descriptor_connected B hc l beta (starWindow B hc l beta q W hShort)

def starGraphIndex {K M : ℕ} {W : ℝ} (q : PositiveStars B hc l beta K M W) :
    GraphIndex K M := by
  let D:=starDescriptor B hc l beta q.val
  have hq : D.components≤K+1:=
    (connected_components_le D (star_connected B hc l beta q.val W q.property.2.1)).trans
      (Nat.add_le_add_right q.property.1 1)
  exact ⟨⟨q.val.catalogue.card,Nat.lt_succ_of_le q.property.1⟩,⟨D.components,by omega⟩,
    q.val.root,⟨D.genus q.val.root,Nat.lt_succ_of_le q.property.2.2.2.1⟩,
    ⟨CutGraphData.cuspCount D q.val.root,Nat.lt_succ_of_le q.property.2.2.2.2⟩,D.edgeVertex⟩

/-- Includes the ACTUAL ordered Window, so distinct physical catalogues
cannot collapse merely because their numerical graph types agree. -/
def starWindowKey {K M : ℕ} {W : ℝ} (q : PositiveStars B hc l beta K M W) :
    Σi : GraphIndex K M,Window B i.1.val W :=
  ⟨starGraphIndex B hc l beta q,starWindow B hc l beta q.val W q.property.2.1⟩

def windowKeyRaw {K M : ℕ} {W : ℝ}
    (t : Σi : GraphIndex K M,Window B i.1.val W) : Finset B.curves.Primitive×ℕ :=
  (Finset.univ.image t.2.val,(graphRoot t.1).val)

theorem windowKeyRaw_starWindowKey {K M : ℕ} {W : ℝ}
    (q : PositiveStars B hc l beta K M W) :
    windowKeyRaw B (starWindowKey B hc l beta q)=rawStarKey B hc l beta q.val := by
  apply Prod.ext
  · exact starWindow_catalogue B hc l beta q.val W q.property.2.1
  · rfl

theorem starWindowKey_injective {K M : ℕ} {W : ℝ} :
    Function.Injective (starWindowKey B hc l beta (K:=K) (M:=M) (W:=W)) := by
  intro q t he
  apply Subtype.ext
  apply rawStarKey_injective B hc l beta
  simpa only [windowKeyRaw_starWindowKey] using congrArg (windowKeyRaw B) he

/-- Finiteness comes from the actual short Window pool and the bounded
labelled graph indices, including the original component label. -/
instance positiveStarsFinite (K M : ℕ) (W : ℝ) :
    Finite (PositiveStars B hc l beta K M W) :=
  Finite.of_injective (starWindowKey B hc l beta) (starWindowKey_injective B hc l beta)


end WP.V5.Local.PositiveStarCount
