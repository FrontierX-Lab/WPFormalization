import Vendor.PlanarJordan.Schoenflies.JordanSchoenflies
import Papers.WP.Proof.Topology.PlanarJordanBridge

/-!
# A proved implementation of planar Jordan–Schönflies extension

The vendored relative extension theorem is transported from the Euclidean
plane and interval-parametrized Jordan curves to the original complex-plane
interface. The upstream source revision, necessary module closure, licenses,
and compatibility changes are recorded in `PlanarJordanVendor/UPSTREAM.json`.
-/

namespace WP.Topology.PlanarJordan

/-- Every continuous injection of the actual complex unit circle extends to
an actual homeomorphism of the complex plane. No external classical premise
is required. -/
theorem classics : WP.External.PlanarJordanGeometry.PlanarJordanClassics :=
  WP.Topology.PlanarJordanBridge.classics_of_jordan_schoenflies
    Schoenflies.jordan_schoenflies_of_homeomorph

/-- The exact original interface field, now supplied by the proved
Jordan–Schönflies implementation. -/
theorem extend_circle (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) (hf : Function.Injective f) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z : Metric.sphere (0 : ℂ) 1, e z.val = f z :=
  classics.extend_circle f hf

end WP.Topology.PlanarJordan
