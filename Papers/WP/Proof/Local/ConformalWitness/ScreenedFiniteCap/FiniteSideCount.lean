import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FiniteSideUniqueness
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistWindow

/-! Counting all actual finite sides in an original waist-distance box.
A planar and moduli screen can only restrict this geometrically defined set. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- Genuine finite sides of original simple waists meeting the root-distance
box. A side is determined by its actual open complementary region. -/
def finiteRootedWaistSides (R L : ℝ) : Set (Classes.Primitive l.group × Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group)) :=
  {p | p.1∈nearbyPrimitiveWaists Γ l R L ∧
    InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ (Classes.representative l.group p.1).axis)
      (Ico 0 (Classes.length l.group p.1)) ∧
    ∃ x∉Classes.trace l.group p.1,p.2=connectedComponentIn (Classes.trace l.group p.1)ᶜ x ∧
      WP.Geometry.HyperbolicModel.OrbitSurface.area l.group p.2≠⊤}

/-- Every actual finite side in the box determines its waist injectively on
an infinite-area quotient. Hence all its further screens satisfy the exact
uniform bound from the original primitive window. -/
theorem finite_rooted_waist_sides_card_bound (C : QuotientClassicalGeometry)
    (R L : ℝ) (hR : 0≤R) (hL : 0≤L) :
    ∃ M : ℕ,∀ (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
      [DiscreteTopology l.group] [IsCancelSMul l.group ℍ],
      WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ=⊤ →
      (finiteRootedWaistSides Γ l R L).Finite ∧ (finiteRootedWaistSides Γ l R L).ncard≤M := by
  obtain ⟨M,hM⟩ := actual_nearby_primitive_waists_card_bound C R L hR hL
  refine ⟨M,fun Γ l hd hf hArea=>?_⟩
  let : DiscreteTopology l.group := hd
  let : IsCancelSMul l.group ℍ := hf
  let S := finiteRootedWaistSides Γ l R L
  let P := nearbyPrimitiveWaists Γ l R L
  let f (p : S) : P := ⟨p.val.1,p.property.1⟩
  have hInj : Function.Injective f := by
    rintro ⟨⟨a,U⟩,hU⟩ ⟨⟨b,V⟩,hV⟩ he
    have hab : a=b := congrArg (fun c : P=>c.val) he
    apply Subtype.ext
    apply Prod.ext hab
    clear he
    subst b
    obtain ⟨_,hS,x,hx,hEU,hxA⟩ := hU
    obtain ⟨_,_,y,hy,hEV,hyA⟩ := hV
    rw [hEU] at hxA
    rw [hEV] at hyA
    exact hEU.trans ((actual_simple_waist_finite_side_unique l.group a hS hArea x y hx hy hxA hyA).trans hEV.symm)
  have hP := hM Γ l
  let : Finite P := hP.1.to_subtype
  let : Finite S := Finite.of_injective f hInj
  refine ⟨Set.toFinite S,?_⟩
  calc
    S.ncard = Nat.card S := (Nat.card_coe_set_eq S).symm
    _ ≤ Nat.card P := Nat.card_le_card_of_injective f hInj
    _ = P.ncard := Nat.card_coe_set_eq P
    _ ≤ M := hP.2

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
