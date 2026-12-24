import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderH1DensityProof
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.CylinderH1DensityTarget

/-! ONE isolated ordinary leaf, EXACTLY the density target approved in
398d4be2b2aa5b5965541d175b2ae7719fb0a162b016a8462c22a91dcb49c06f.
Driver 23.9/10 and 23.22/23, with the separately recorded D1--D7 cylinder
translations deferred. No uniform-width constant, energy, kappa or spectral
comparison is included in this classical leaf. -/

noncomputable section

namespace WP.V5.Stage1.FermiCollar.ApprovedClassical

open ClassicalTargets

/-- Same function and weak gradients, true periodic C1 approximation and BOTH traces. -/
theorem cylinder_h1_density : CylinderH1DensityTarget := cylinder_h1_density_native

end WP.V5.Stage1.FermiCollar.ApprovedClassical
