import Papers.WP.Proof.Local.GenuineCutModuli.ActualNativeChamberEuler

/-! The Euler number on every original canonical WP piece comes from the native cut. -/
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

open private canonicalCutRepresentativeIsomorphic actualWPStableFixedCurveData from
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
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

private theorem canonical_euler_catalogue {g n : ℕ} (st : Stable g n)
    (x : actualWPModuli g n (fun _ => 0)) :
    let F := actualWPCofiniteCurveData g n
    ∀ (r : ℕ) (κ : Fin r → (F.model x).curves.Primitive) hi hs hd (E : MulticurveCutData n r)
      (iso : (F.orderedCut x κ hi hs hd).val.val.Isomorphism E) (c : Fin E.components),
      let J := (F.realizeCut x κ hi hs hd E iso).piece c
      realizedEuler (F.model x).surface (J.point '' intrinsicInterior J.model)
        (2 - 2 * (J.model.genus : ℤ) - J.model.cusps - J.model.boundaries) := by
  intro F
  let hSource := exists_actual_WP_stable_curve_source g n st
  let s := hSource.choose
  let C := hSource.choose_spec.choose
  let Γ := cofiniteMarkedImage (s x)
  let Fs := actualWPStableFixedCurveData g n st
  have e : F = Fs := by
    unfold F Fs actualWPCofiniteCurveData
    rw [dite_eq_left st]
  rw [e]
  intro r κ hi hs hd E iso c
  let l := (C x).lift
  let : DiscreteTopology l.group := (C x).discrete
  let : IsCancelSMul l.group ℍ := (C x).free
  let P := (C x).peripheral
  let hf := actual_reference_native_finite_area Γ l
  let α := componentEquiv l.group κ hi hs hd hf (peripheralCuspClassEquiv Γ.val l P)
  exact native_chamber_realized_euler l.group (orderedCut l.group κ) hf
    (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
    (α.symm (iso.vertexEquiv.symm c))

set_option maxHeartbeats 1500000 in
-- Match the native catalogue to the same representative used by the actual original orbit.
theorem actual_wp_cut_piece_euler {g n r : ℕ} (st : Stable g n)
    (t : (T₀).Orbit g n r) (x : actualWPModuli g n (fun _ => 0))
    (κ : Fin r → (H).Primitive g n x) (ht : (T₀).orbitMem t x κ)
    (c : Fin ((T₀).cut t).components) :
    let J := ((J₀).cut t x κ ht).piece c
    realizedEuler ((A).model g n x).surface (J.point '' intrinsicInterior J.model)
      (2 - 2 * (J.model.genus : ℤ) - J.model.cusps - J.model.boundaries) := by
  let hi := (T₀).orbit_injective t x κ ht
  let hs := (T₀).orbit_simple t x κ ht
  let hd := (T₀).orbit_disjoint t x κ ht
  let iso := (canonicalCutRepresentativeIsomorphic I h t x κ hi hs hd ht).some
  exact canonical_euler_catalogue st x r κ hi hs hd ((T₀).cut t) iso c

end WP.V5.GenuineChildCut
