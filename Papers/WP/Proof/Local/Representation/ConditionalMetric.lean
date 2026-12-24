import Papers.WP.Proof.Local.Representation.GeometrySpecifications

/-! Installing the specific orbit-distance formula as a native metric requires
only its stated classical geometry proof. This file does not supply that proof.
It does not accept an arbitrary metric or replace the actual Dirichlet area. -/

noncomputable section
open Set Topology Metric
namespace WP.V5.Local.Representation

/-- The native metric, if the exact classical quotient specification is proved.
The type's topology remains the existing quotient topology definitionally. -/
@[instance_reducible] def metricSpaceFromSpecification (Γ : SurfaceGroup) (h : QuotientGeometrySpecification Γ) :
    MetricSpace (OrbitSurface Γ) := by
  rcases h with ⟨hsym, htri, hsep, htop, _, _, _, _⟩
  exact MetricSpace.ofDistTopology (quotientDistance Γ) (quotientDistance_self Γ)
    hsym htri htop (fun x y hxy => (hsep x y).mp hxy)

/-- The installed metric has exactly the fixed geometric distance formula. -/
theorem installed_dist_eq (Γ : SurfaceGroup) (h : QuotientGeometrySpecification Γ)
    (x y : OrbitSurface Γ) :
    let := metricSpaceFromSpecification Γ h
    dist x y = quotientDistance Γ x y := by
  rcases h with ⟨hsym, htri, hsep, htop, hD, hi, hs, ha⟩
  rfl

/-- Native closed metric balls agree with the explicit restricted-ambient balls. -/
theorem native_closedBall_eq (Γ : SurfaceGroup) (h : QuotientGeometrySpecification Γ) (r : ℝ) :
    let := metricSpaceFromSpecification Γ h
    Metric.closedBall (root Γ) r = ambientClosedBall Γ r := by
  let := metricSpaceFromSpecification Γ h
  ext x
  simp only [Metric.mem_closedBall, ambientClosedBall, Set.mem_ofPred_eq]
  rw [installed_dist_eq Γ h x (root Γ), h.1 x (root Γ)]

end WP.V5.Local.Representation
