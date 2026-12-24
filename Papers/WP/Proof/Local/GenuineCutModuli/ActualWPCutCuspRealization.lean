import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPLoopCuspCatalogue

/-! Each realized peripheral loop identifies its labelled vertex on the original WP cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.NativeQuotient WP.Geometry.HyperbolicCusps

open private canonicalCutRepresentativeIsomorphic from
  Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCurveGeometry

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "W₀" => actualCanonicalPositiveWPSource I h
local notation "T₀" => actualCanonicalWPMulticurveTopology I h
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I h
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I h
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I h

local notation "J₀" => actualCanonicalWPCuts I h

set_option maxHeartbeats 1500000 in
-- Match the native catalogue to the same representative used by the actual original orbit.
theorem actual_wp_cusp_vertex_of_loop {g n r : ℕ} (st : Stable g n)
    (t : (T₀).Orbit g n r) (x : actualWPModuli g n (fun _ => 0))
    (κ : Fin r → (H).Primitive g n x) (ht : (T₀).orbitMem t x κ)
    (j : Fin n) (c : Fin ((T₀).cut t).components) :
    let J := ((J₀).cut t x κ ht).piece c
    let a := (((W₀).typeData g n st).sourceCusps x).peripheral.generator j
    realizedDeckLoop ((A).model g n x).surface (J.point '' intrinsicInterior J.model)
      (pslToIsometryHom (a : PSL2)) → ((T₀).cut t).cuspVertex j = c := by
  let hi := (T₀).orbit_injective t x κ ht
  let hs := (T₀).orbit_simple t x κ ht
  let hd := (T₀).orbit_disjoint t x κ ht
  let iso := (canonicalCutRepresentativeIsomorphic I h t x κ hi hs hd ht).some
  exact actual_wp_cut_cusp_catalogue I h st x j r κ hi hs hd ((T₀).cut t) iso c

end WP.V5.GenuineChildCut
