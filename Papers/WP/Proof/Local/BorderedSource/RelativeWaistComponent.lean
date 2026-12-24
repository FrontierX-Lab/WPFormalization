import Papers.WP.Proof.Local.BorderedSource.PrimitiveCoordinates
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponentArea
import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes
import Papers.WP.Proof.Local.CoreMarking.CoreInvariance

/-! Restricting a marked waist complement to the actual convex core
does not split the component selected by any real point of that core.
The chord witnessing the full component already stays in the core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover
open WP.V5.Local.CoreMarking (coreDomain_smul)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WordGraphBorel (translatedAxis)
open WP.V5.Local.BorderedWP (convexCoreRegion)
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicDirichlet

/-- The connected component on the actual closed core is exactly the
restriction of the whole surface component. This includes choosing
the root on a genuine inherited cuff of the core. -/
theorem relative_core_waist_component (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSLAxis Γ) (x : ℍ) (hx : x ∈ coreDomain Γ.val.group)
    (hRoot : projection Γ x ∉ projection Γ '' axisSet (a.deck : PSL2)) :
    let p : CorePoint Γ := ⟨projection Γ x, ⟨x,hx,rfl⟩⟩
    let T : Set (CorePoint Γ) := Subtype.val ⁻¹' (projection Γ '' axisSet (a.deck : PSL2))
    connectedComponentIn Tᶜ p =
      Subtype.val ⁻¹' waistOpenSide Γ (a.deck : PSL2) x := by
  let p : CorePoint Γ := ⟨projection Γ x,⟨x,hx,rfl⟩⟩
  let W := projection Γ '' axisSet (a.deck : PSL2)
  let T : Set (CorePoint Γ) := Subtype.val ⁻¹' W
  let R := connectedComponentIn Tᶜ p
  have hp : p ∈ Tᶜ := hRoot
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  change R = Subtype.val ⁻¹' waistOpenSide Γ (a.deck : PSL2) x
  ext q
  constructor
  · intro hq
    have hConn : IsPreconnected (Subtype.val '' R) :=
      isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
    have hIn : Subtype.val '' R ⊆ Wᶜ := by
      rintro _ ⟨z,hz,rfl⟩
      change z ∈ Tᶜ
      exact connectedComponentIn_subset Tᶜ p hz
    exact hConn.subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hp)) hIn (mem_image_of_mem _ hq)
  · intro hq
    obtain ⟨y,hy,hY⟩ := q.property
    have hSide : projection Γ y ∈ waistOpenSide Γ (a.deck : PSL2) x := by
      rw [hY]
      exact hq
    obtain ⟨g,hg,hChord⟩ :=
      (sameWaistSide_iff_native_component Γ l a.deck a.deck.property hAx x y).mpr hSide
    have hGy : g • y ∈ coreDomain Γ.val.group := by
      rw [← coreDomain_smul Γ (⟨g,hg⟩ : Deck Γ)]
      exact mem_image_of_mem _ hy
    have hCore (t : unitInterval) : kleinSegment x (g • y) t ∈ coreDomain Γ.val.group :=
      kleinSegment_mem _ (coreDomain_convex Γ.val.group) _ _ hx hGy t
    let w (t : unitInterval) : CorePoint Γ :=
      ⟨projection Γ (kleinSegment x (g • y) t),⟨_,hCore t,rfl⟩⟩
    have hContinuous : Continuous w := by
      apply Continuous.subtype_mk
      exact (continuous_projection Γ).comp
        ((continuous_kleinSegment x).comp (continuous_const.prodMk continuous_id))
    have h0 : w 0 = p := by
      apply Subtype.ext
      change projection Γ (kleinSegment x (g • y) 0) = projection Γ x
      exact congrArg (projection Γ) (kleinSegment_zero x (g • y))
    have h1 : w 1 = q := by
      apply Subtype.ext
      change projection Γ (kleinSegment x (g • y) 1) = q.val
      exact (congrArg (projection Γ) (kleinSegment_one x (g • y))).trans
        ((projection_smul Γ ⟨g,hg⟩ y).trans hY)
    have hAvoid : range w ⊆ Tᶜ := by
      rintro _ ⟨t,rfl⟩ ⟨z,hz,hZ⟩
      have hEq : projection Γ z = projection Γ (kleinSegment x (g • y) t) := hZ
      obtain ⟨d,hD⟩ := (projection_eq_iff Γ _ _).mp hEq
      exact hChord t (mem_iUnion.mpr ⟨d,z,hz,hD⟩)
    exact (isPreconnected_range hContinuous).subset_connectedComponentIn ⟨0,h0⟩ hAvoid ⟨1,h1⟩

end WP.V5.Local.BorderedSource
