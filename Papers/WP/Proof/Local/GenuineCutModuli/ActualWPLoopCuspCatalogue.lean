import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts
import Papers.WP.Proof.Local.GenuineCutModuli.ActualNativeLoopCuspVertex

/-! Read the cusp directly from the actual stable zero-slice WP source and its own cut. -/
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

open private actualWPStableFixedCurveData from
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

set_option maxHeartbeats 1800000 in
-- Unfold only the stable curve provider. Transport the deck generator as a PSL element.
theorem actual_wp_cut_cusp_catalogue {g n : ℕ} (st : Stable g n)
    (x : actualWPModuli g n (fun _ => 0)) (j : Fin n) :
    let F := actualWPCofiniteCurveData g n
    let a := (((W₀).typeData g n st).sourceCusps x).peripheral.generator j
    ∀ (r : ℕ) (κ : Fin r → (F.model x).curves.Primitive) hi hs hd (E : MulticurveCutData n r)
      (iso : (F.orderedCut x κ hi hs hd).val.val.Isomorphism E) (c : Fin E.components),
      let J := (F.realizeCut x κ hi hs hd E iso).piece c
      realizedDeckLoop (F.model x).surface (J.point '' intrinsicInterior J.model)
        (pslToIsometryHom (a : PSL2)) → E.cuspVertex j = c := by
  intro F a
  let hSource := exists_actual_WP_stable_curve_source g n st
  let s := hSource.choose
  let C := hSource.choose_spec.choose
  let Γ := cofiniteMarkedImage (s x)
  let Fs := actualWPStableFixedCurveData g n st
  have e : F = Fs := by
    unfold F Fs actualWPCofiniteCurveData
    rw [dite_eq_left st]
  have hgen {U V : SurfaceGroup} (e : U = V) (D : LabelledCuspGeometry V n) :
      (((e.symm ▸ D : LabelledCuspGeometry U n).peripheral.generator j) : PSL2) =
        (D.peripheral.generator j : PSL2) := by
    cases e
    rfl
  have hG : sourceGroup (F.model x).surface (F.regularity x) = Γ.val :=
    (congrArg (fun D => sourceGroup (D.model x).surface (D.regularity x)) e).trans
      (actualCofiniteQuotientSource_group Γ (C x) (Fs.regularity x))
  have ha : (a : PSL2) = ((C x).peripheral.generator j : PSL2) := hgen hG (C x)
  rw [ha,e]
  intro r κ hi hs hd E iso c
  let l := (C x).lift
  let : DiscreteTopology l.group := (C x).discrete
  let : IsCancelSMul l.group ℍ := (C x).free
  let P := (C x).peripheral
  have hact (z : ℍ) : pslToIsometryHom (P.generator j : PSL2) z =
      (peripheralPrimitive Γ.val l P j).val • z := by
    rw [pslToIsometryHom_apply,← peripheralLift_project Γ.val l P j,← l.projects]
    rfl
  exact native_cusp_vertex_of_realized_loop l.group (actual_reference_native_finite_area Γ l)
    (peripheralCuspClassEquiv Γ.val l P) κ hi hs hd E iso j
    (peripheralPrimitive Γ.val l P j) rfl _ hact c

end WP.V5.GenuineChildCut
