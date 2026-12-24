import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarCentralImage
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeMixedMarking

/-! Literal projection and the full native core area on the canonical WP cut. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.NativeQuotient WP.Geometry.HyperbolicCusps


open WP.V5.NativeCoordinates WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

section Native
variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n k : ℕ}
  (κ : Fin k → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "F" => orderedCut l.group κ
local notation "hS" => orderedCut_simple l.group κ hs
local notation "hD" => orderedCut_disjoint l.group κ hd
local notation "C" => cutData l.group κ hi hs hd hf β
local notation "α" => componentEquiv l.group κ hi hs hd hf β

variable (c : Fin (cutData l.group κ hi hs hd hf β).components)

local notation "v" => (α).symm c
local notation "z" => GlobalFactory.lift l.group F v
local notation "hz" => GlobalFactory.lift_mem l.group F v
local notation "Γc" => cutSurface Γ.val l F z

theorem native_classical_piece_coordinate :
    let V := FiniteCut.MarkedCut.pieceAt l.group κ hi hs hd hf β c
    (∀ x ∈ V.model.surface.domain,
      V.point (V.model.surface.project x) = OrbitSurface.projection l.group x) ∧
    ∃ (U : SurfaceGroup) (D : CoreCoordinateRealization V.model.surface U), D.coordinate = 1 := by
  intro V
  let m := orderedNativeMixedLift Γ l κ hi hs hd hf β c
  let C₀ := finiteCutCoreCoordinates Γc m (quotientGeometrySpecification_of_lift _ m)
    l.group hf F hS hD z hz rfl (native_cofinite_pieceDomain_eq_core Γ l κ hs hd z hz)
  exact ⟨IntrinsicBoundary.intrinsicPiece_project l.group F z hz hf hS hD,Γc,C₀,rfl⟩
end Native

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

private theorem canonical_coordinate_catalogue {g n : ℕ} (st : Stable g n)
    (x : actualWPModuli g n (fun _ => 0)) :
    let F := actualWPCofiniteCurveData g n
    ∀ (r : ℕ) (κ : Fin r → (F.model x).curves.Primitive) hi hs hd (E : MulticurveCutData n r)
      (iso : (F.orderedCut x κ hi hs hd).val.val.Isomorphism E) (c : Fin E.components),
      let J := (F.realizeCut x κ hi hs hd E iso).piece c
      (∀ y ∈ J.model.surface.domain,
        J.point (J.model.surface.project y) = (F.model x).surface.project y) ∧
      ∃ (U : SurfaceGroup) (D : CoreCoordinateRealization J.model.surface U),
        D.coordinate = 1 := by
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
  exact native_classical_piece_coordinate Γ l κ hi hs hd hf (peripheralCuspClassEquiv Γ.val l P)
    (iso.vertexEquiv.symm c)

set_option maxHeartbeats 1500000 in
-- Match the native catalogue to the same representative used by the actual original orbit.
theorem actual_wp_piece_coordinate {g n r : ℕ} (st : Stable g n)
    (t : (T₀).Orbit g n r) (x : actualWPModuli g n (fun _ => 0))
    (κ : Fin r → (H).Primitive g n x) (ht : (T₀).orbitMem t x κ)
    (c : Fin ((T₀).cut t).components) :
    let J := ((J₀).cut t x κ ht).piece c
    (∀ y ∈ J.model.surface.domain,
      J.point (J.model.surface.project y) = ((A).model g n x).surface.project y) ∧
    ∃ (U : SurfaceGroup) (D : CoreCoordinateRealization J.model.surface U),
      D.coordinate = 1 := by
  let hi := (T₀).orbit_injective t x κ ht
  let hs := (T₀).orbit_simple t x κ ht
  let hd := (T₀).orbit_disjoint t x κ ht
  let iso := (canonicalCutRepresentativeIsomorphic I h t x κ hi hs hd ht).some
  exact canonical_coordinate_catalogue st x r κ hi hs hd ((T₀).cut t) iso c

end WP.V5.GenuineChildCut
