import Papers.WP.Proof.Local.NativeCoreDeck.Generic
import Papers.WP.Proof.Geometry.ActualFiniteCutQuotientSurface
import Papers.WP.Proof.Local.Joint.SourceSurface

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.V5.Local.NativeCoreDeck
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge FiniteCut

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (hf : OrbitSurface.area Delta univ ≠ ⊤) (F : Finset (Classes.Primitive Delta))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
    (Ico 0 (Classes.length Delta c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Delta c) (Classes.trace Delta d))
  (z : ℍ) (hz : z ∈ cutOpen Delta F)

/-- The actual finite core's deck-isometry presentation is exactly its
inherited subgroup lift. The core domain is not replaced by all H². -/
theorem finite_cut_sourceDeck (Gamma : Subgroup PSL2) (l : SL2Lift Gamma)
    (hGroup : l.group=pieceGroup Delta F z) :
    sourceDeck (finiteCutQuotientSurface Delta hf F hs hd z hz)=Gamma := by
  apply sourceDeck_eq_of_lift _ Gamma l
  rw [hGroup]
  rfl

/-- The actual finite core has the same discrete TF effective PSL subgroup,
although its complete funnel extension can have infinite coarea. -/
theorem finite_cut_regularity (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (hGroup : l.group=pieceGroup Delta F z) :
    DeckRegularity (finiteCutQuotientSurface Delta hf F hs hd z hz) := by
  have he := finite_cut_sourceDeck Delta hf F hs hd z hz Gamma.val.group l hGroup
  constructor
  · rw [he]
    exact Gamma.property.1
  · rw [he]
    exact Gamma.property.2

end WP.V5.Local.NativeCoreDeck
