import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.Physical
import Papers.WP.Proof.Local.PositiveGenusNativeEnvelope.Geometry
import Papers.WP.Proof.Local.SignedWPIntegrability.WP

/-! The original W.3 estimate on every actual physical full-support carrier.
Core area is read on the carrier's actual interior and the entire perimeter
is read on its canonical completion, with one term per formal boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.SignedRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.SupportConjugation WP.V5.Local.CoreMarking WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.ActualCutFibre
open WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Local.PositiveEnvelope
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

private theorem boundary_length_after_group_eq {Γ Ξ : SurfaceGroup} {k : ℕ}
    (e : Γ = Ξ) (b : BoundarySystem Ξ k) (i : Fin k) :
    (e.symm ▸ b : BoundarySystem Γ k).lengths i = b.lengths i := by
  subst Ξ
  rfl

/-- Exact W.3 for the original ambient-supported integral of every physical
carrier. One constant is selected before surfaces, orders and tests. The
physical perimeter retains both germs of a self-paired boundary. -/
theorem uniform_physical_rooted_fibre_w3 (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
      (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
      (n : ℕ) (beta : Fin n ≃ ParabolicCuspClass l.group)
      (SP : SupportingPieceClassics B hc) (Y : CarrierImage B hc SP)
      (j : ℕ) (_hj : 0 < j) (f : WindowTuple R j → ℝ) (_hf : Measurable f)
      (K : ℝ) (_hK : 0 ≤ K) (_ht : ∀ a, |f a| ≤ K),
      |physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f) Y| ≤
        (M : ℝ)^j*K*((B.surface.area Y.val).toReal+
          boundaryLength (carrierRootPiece B hc l beta SP Y).boundary*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩ := uniform_native_window_signed_fibre R hR
  refine ⟨M,?_⟩
  intro B hc h l n beta SP Y j hj f hf K hK hTest
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let q := carrierRecord B hc l beta SP Y
  let kap := nativeEdges B hc l q.catalogue
  let ki := nativeEdges_injective B hc l q.catalogue
  let ks := nativeEdges_simple B hc l q.catalogue q.simple
  let kd := nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let F := MarkedCut.orderedCut l.group kap
  let fs := MarkedCut.orderedCut_simple l.group kap ks
  let fd := MarkedCut.orderedCut_disjoint l.group kap kd
  let HF := source_lift_finite_area B.surface hc l
  let z := componentPoint B hc l kap ki ks kd beta q.root
  have hz : z ∈ cutOpen l.group F := GlobalFactory.lift_mem l.group F _
  let N := componentNativeSurface B hc l kap ki ks kd beta q.root
  let HN := actual_regularity (sourceGroup B.surface h) l F z HF fs fd hz
  let HC := nativeCut_source_core B hc h l F fs fd z hz
  let Q := recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
  have hGamma : sourceGroup N HN = componentGroup B hc h l kap ki ks kd beta q.root := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    apply Set.ext
    intro a
    change a ∈ sourceDeck N ↔ a ∈ (cutSurface (sourceGroup B.surface h) l F z).val.group
    exact nativeCut_sourceDeck B hc h l F fs fd z hz ▸ Iff.rfl
  let b := componentBoundaries B hc h l kap ki ks kd beta q.root
  let bk : BoundarySystem (sourceGroup N HN) Q.model.boundaries := hGamma.symm ▸ b
  have hPerimeter : (∑ i : Fin Q.model.boundaries, bk.lengths i) = boundaryLength Q.boundary := by
    apply Finset.sum_congr rfl
    intro i _
    exact (boundary_length_after_group_eq hGamma b i).trans (nativeBoundary_lengths B hc h l F fs fd z hz i)
  have hImage : Q.point '' intrinsicInterior Q.model = Y.val :=
    (selectedRoot_image B hc l beta SP Y).symm.trans (normalized_image B hc l SP Y)
  have hArea : N.area univ = B.surface.area Y.val := by
    calc
      _ = Q.model.surface.area univ := actual_record_native_area_eq_source B hc l beta q
      _ = B.surface.area (Q.point '' intrinsicInterior Q.model) :=
        (pieceAt_region B hc l kap ki ks kd beta q.root).area_image.symm
      _ = _ := congrArg B.surface.area hImage
  have hold := (hM l.group HF F fs fd z hz HN HC Q.model.boundaries bk j f hf K hK hTest).2.2.2
  change |signedFibre (starGroup B hc l beta h q) R j (extendWindowTest f)| ≤
    (M : ℝ)^j*K*((N.area univ).toReal+
      (∑ i : Fin Q.model.boundaries, bk.lengths i)*Real.sinh (R/2)) at hold
  change |signedFibre (starGroup B hc l beta h (carrierRecord B hc l beta SP Y))
    R j (extendWindowTest f)| ≤ _ at hold
  rw [native_carrier_signed_eq_physical B hc h l beta SP R hR j f hf K hK hTest Y,
    hArea,hPerimeter] at hold
  exact hold

/-- W.3 on the exact physical carrier, with its complete rooted cut
record supplied before the length test. Both boundary germs still contribute. -/
theorem uniform_physical_rooted_fibre_w3_with_carrier_record (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
      (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
      (n : ℕ) (beta : Fin n ≃ ParabolicCuspClass l.group)
      (SP : SupportingPieceClassics B hc) (Y : CarrierImage B hc SP),
      ∃ q : StarRecord B hc l beta,
      let Q := recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root
      Q.point '' intrinsicInterior Q.model = Y.val ∧
      ∀ (j : ℕ) (_hj : 0 < j) (f : WindowTuple R j → ℝ) (_hf : Measurable f)
        (K : ℝ) (_hK : 0 ≤ K) (_ht : ∀ a, |f a| ≤ K),
        |physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f) Y| ≤
          (M : ℝ)^j*K*((B.surface.area Y.val).toReal+
            boundaryLength Q.boundary*Real.sinh (R/2)) := by
  obtain ⟨M, hBound⟩ := uniform_physical_rooted_fibre_w3 R hR
  refine ⟨M, fun B hc h l n beta SP Y => ?_⟩
  exact ⟨carrierRecord B hc l beta SP Y, carrier_record_image_eq B hc l beta SP Y,
    hBound B hc h l n beta SP Y⟩

end WP.V5.SignedRecords

namespace WP.V5.SignedWP
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.TupleIntegral WP.V5.ActualSignedFibre WP.V5.Spectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)

/-- The fixed physical-length WP integral in W.3 obeys the same exact
area/perimeter constant times the original full orbifold WP volume. In
particular the signed current whose integral occurs in W.7 is integrable. -/
theorem uniform_fixed_type_wp_fibre_w3 (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ (h a k : ℕ) (hs : WP.Stable h (a+k)) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
      (j : ℕ) (_hj : 0 < j) (f : WindowTuple R j → ℝ) (_hf : Measurable f)
      (K : ℝ) (_hK : 0 ≤ K) (_hTest : ∀ t, |f t| ≤ K),
      Integrable (sameGSignedFibre (W0.typeData h (a+k) hs) (S.typeSource h (a+k) hs)
        (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx) R j (extendWindowTest f))
        (G.wpMeasure h (a+k) (carrierBoundaryLengths a x)) ∧
      |signedWPIntegral W0 S h a k hs x hx R j f| ≤
        (M : ℝ)^j*K*(2*Real.pi*(2*(h:ℝ)+(a:ℝ)+(k:ℝ)-2)+
          (∑ i : Fin k, x i)*Real.sinh (R/2))*
        wpVolume G h (a+k) (carrierBoundaryLengths a x) := by
  obtain ⟨M,hM⟩ := uniform_sameG_window_bound R hR
  refine ⟨M,?_⟩
  intro h a k hs x hx j hj f hf K hK hTest
  let L := carrierBoundaryLengths a x
  let hL := carrier_lengths_nonnegative a x hx
  let src := W0.typeData h (a+k) hs
  let slice := S.typeSource h (a+k) hs
  let μ := G.wpMeasure h (a+k) L
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (G.finite_volume h (a+k) L hs hL)⟩
  have hsL : (∑ i : Fin (a+k), L i) = ∑ i : Fin k, x i := by
    simp [L,carrierBoundaryLengths,Fin.sum_univ_add]
  have hA : 2*Real.pi*(2*(h:ℝ)+((a+k:ℕ):ℝ)-2) =
      2*Real.pi*(2*(h:ℝ)+(a:ℝ)+(k:ℝ)-2) := by
    push_cast
    ring
  refine ⟨integrable_sameGSignedFibre src slice L hL R hR j f hf K hK hTest,?_⟩
  have hpt := hM P G H A hc SB h (a+k) hs src slice L hL j f hf K hK hTest
  rw [hsL,hA] at hpt
  unfold signedWPIntegral
  simpa only [Real.norm_eq_abs,Measure.real,wpVolume] using
    norm_integral_le_of_norm_le_const (μ := μ)
      (f := sameGSignedFibre src slice L hL R j (extendWindowTest f))
      (Filter.Eventually.of_forall (fun Y => by simpa only [Real.norm_eq_abs] using hpt Y))

end WP.V5.SignedWP
