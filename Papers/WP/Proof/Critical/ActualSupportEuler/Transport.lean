import Papers.WP.Proof.External.ShortFundamentalGroupGeometry
import Papers.WP.Proof.Geometry.ActualCorePI1.HomotopyMaps
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Primitive

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped Classical
namespace WP.V5.Stage1.SupportEuler
open Set WP.External.HyperbolicPacking WP.External.ShortFundamentalGroupGeometry

/-- A true same-surface homeomorphism and unchanged negative Euler transport
the original interface. The final actual constructors supply these hypotheses. -/
theorem surfaceClassics_transport (B₀ : BorderedGeometry.{0,0})
    (B : BorderedGeometry.{u,v}) (e : B.surface.Point ≃ₜ B₀.surface.Point)
    (he : B.negativeEuler = B₀.negativeEuler) (S : SurfaceFundamentalGroupClassics B₀) :
    SurfaceFundamentalGroupClassics B where
  generator_lower_bound x s hs := by
    let f := FundamentalGroup.map (⟨e, e.continuous⟩ : C(B.surface.Point, B₀.surface.Point)) x
    have hf : Function.Surjective f := (CorePI1.pi1_map_homeomorph_bijective e x).2
    have ht : Subgroup.closure (s.image f : Set (FundamentalGroup B₀.surface.Point (e x))) = ⊤ := by
      rw [Finset.coe_image]
      calc
        Subgroup.closure (f '' (s : Set (FundamentalGroup B.surface.Point x))) =
            (Subgroup.closure (s : Set (FundamentalGroup B.surface.Point x))).map f :=
          (MonoidHom.map_closure f _).symm
        _ = ⊤ := by rw [hs]; exact Subgroup.map_top_of_surjective f hf
    simpa only [he] using
      (S.generator_lower_bound (e x) (s.image f) ht).trans Finset.card_image_le

/-- ULift changes no actual genus, ends, negative Euler, or fundamental group.
There is no arbitrary high-universe data reduction. -/
theorem liftSurfaceClassics (B₀ : BorderedGeometry.{0,0})
    (S : SurfaceFundamentalGroupClassics B₀) :
    SurfaceFundamentalGroupClassics (IntrinsicULift.liftBordered.{u,v} B₀) :=
  surfaceClassics_transport B₀ (IntrinsicULift.liftBordered.{u,v} B₀)
    (IntrinsicULift.pointEquiv.{u} B₀.surface.Point).toHomeomorph rfl S

end WP.V5.Stage1.SupportEuler
