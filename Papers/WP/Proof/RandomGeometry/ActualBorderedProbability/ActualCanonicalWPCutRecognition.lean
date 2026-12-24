import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPPantsRecognition
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCurveGeometry

/-! Recognition on the actual canonical cut pieces with their original labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.Combinatorics.StableCutData
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicCusps

private def RecognizesComponents {g n : ℕ}
    (D : CofiniteWPCurveData (actualWPModuli g n (fun _ => 0)) g n) : Prop :=
  ∀ {r : ℕ} (x : actualWPModuli g n (fun _ => 0)) (κ : Fin r → (D.model x).curves.Primitive)
    (hi : Injective κ) (hs : ∀ i, projectedOriginalCurveSimple (D.model x) (κ i))
    (hd : ∀ i j, i ≠ j →
      Disjoint ((D.model x).curves.trace (κ i)) ((D.model x).curves.trace (κ j)))
    (E : MulticurveCutData n r)
    (iso : (D.orderedCut x κ hi hs hd).val.val.Isomorphism E) (c : Fin E.components),
    RecognizesPants ((D.realizeCut x κ hi hs hd E iso).piece c).model

set_option maxHeartbeats 1500000 in
-- The fixed-length realization reduces to its chosen native cofinite lift.
private theorem canonical_recognizes_components (g n : ℕ) :
    RecognizesComponents (actualWPCofiniteCurveData g n) := by
  unfold actualWPCofiniteCurveData
  split
  · rename_i st
    intro r x κ hi hs hd E iso c
    let source := exists_actual_WP_stable_curve_source g n st
    let C := source.choose_spec.choose x
    let Γ := cofiniteMarkedImage (source.choose x)
    let : DiscreteTopology C.lift.group := C.discrete
    let : IsCancelSMul C.lift.group ℍ := C.free
    exact native_actual_cut_recognizes_pants C.lift.group
      (actual_reference_native_finite_area Γ C.lift)
      (peripheralCuspClassEquiv Γ.val C.lift C.peripheral) κ hi hs hd E iso c
  · rename_i h
    intro r x
    exact (actualWPModuli_isEmpty_of_not_stable g n (fun _ => 0) h).false x |>.elim

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I h
local notation "T₀" => actualCanonicalWPMulticurveTopology I h

set_option maxHeartbeats 1800000 in
-- Recover the same labelled representative of the actual ordered cut quotient.
theorem actual_canonical_WP_cut_recognizes_pants {g n r : ℕ}
    (o : (T₀).Orbit g n r) (x : actualWPModuli g n (fun _ => 0))
    (κ : Fin r → (H).Primitive g n x) (ho : (T₀).orbitMem o x κ)
    (c : Fin ((T₀).cut o).components) :
    RecognizesPants ((actualCanonicalWPCutComponentRealization I h o x κ ho).piece c).model := by
  let hi := (T₀).orbit_injective o x κ ho
  let hs := (T₀).orbit_simple o x κ ho
  let hd := (T₀).orbit_disjoint o x κ ho
  let Q := (actualWPCofiniteCurveData g n).orderedCut x κ hi hs hd
  have hIso : Nonempty (Q.val.val.Isomorphism o.out.val) := by
    obtain ⟨_, _, _, he⟩ := ho
    exact (rawClass_eq_iff Q.val o.out).mp (he.trans (Quotient.out_eq o).symm)
  exact canonical_recognizes_components g n x κ hi hs hd o.out.val hIso.some c

end WP.V5.GenuineChildCut
