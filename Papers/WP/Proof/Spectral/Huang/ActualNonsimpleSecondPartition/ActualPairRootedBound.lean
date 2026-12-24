import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutKernel
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairWP
import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift

/-! The original signed intersecting/coincident moment on the actual rooted
union records, and the positive-density WP bound for its full variation. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.BoundedCodes WP.V5.CutFullSupport WP.V5.CutComponentFamily WP.V5.CarrierRootedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open scoped MatrixGroups UpperHalfPlane ENNReal BigOperators

section ActualSurface

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (β : Fin n ≃ ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc) (J : IntersectingPair B → CarrierImage B hc SP)

open Classical in
/-- The actual rooted moment indexed by its distinct physical carrier
images. Each image contributes its own signed fibre value before applying
`φ`, so this also reads the sum of the absolute rooted-record weights. -/
def pairCarrierFibreMoment (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ Y ∈ (pairCatalogue B T).image (fun p => (J p).val),
    φ (unionPairFibre B (fun p => (J p).val) Y f q T)

set_option maxHeartbeats 1500000 in
-- The comparison identifies two group representations of the same actual cut piece.
open Classical in
private theorem native_pair_carrier_record_value (h : DeckRegularity B.surface)
    (hJ : ∀ p : IntersectingPair B, ∃ P : SupportingPieceData B {p.val.1.val,p.val.2.val},
      P.piece.point '' intrinsicInterior P.piece.model = (J p).val)
    (Y : CarrierImage B hc SP) (f q : ℝ → ℝ) (T : ℝ) :
    nativeFullCorePairSignedMoment f q T (starGroup B hc l β h (carrierRecord B hc l β SP Y)) =
      unionPairFibre B (fun p => (J p).val) Y.val f q T := by
  let C := carrierRecord B hc l β SP Y
  let κ := nativeEdges B hc l C.catalogue
  let hi := nativeEdges_injective B hc l C.catalogue
  let hs := nativeEdges_simple B hc l C.catalogue C.simple
  let hd := nativeEdges_disjoint B hc l C.catalogue C.disjoint
  let z := componentPoint B hc l κ hi hs hd β C.root
  let F := MarkedCut.orderedCut l.group κ
  let hS := MarkedCut.orderedCut_simple l.group κ hs
  let hD := MarkedCut.orderedCut_disjoint l.group κ hd
  have hz : z ∈ cutOpen l.group F := GlobalFactory.lift_mem l.group F _
  let Γ := originalPairCutCore B hc h l F hS hD z hz
  have hg : (starGroup B hc l β h C).val.val.group.map (MulAut.conj (1 : PSL2)).toMonoidHom =
      Γ.val.val.group := by
    have he : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
      ext x
      simp
    rw [he,Subgroup.map_id]
    rfl
  have hImage : (originalPiece B hc l F hS hD z hz).point ''
      intrinsicInterior (originalPiece B hc l F hS hD z hz).model = Y.val := by
    rw [originalPiece_image,
      ← record_piece_native_image B hc l C.catalogue C.simple C.disjoint β C.root,
      ← record_code_image B hc l C.catalogue C.simple C.disjoint β C.root]
    exact (congrArg (codeImage B hc l) (starRawCode_carrierRecord B hc l β SP Y)).trans
      (codeImage_carrierCode B hc l β SP Y)
  calc
    _ = nativeFullCorePairSignedMoment f q T Γ :=
      nativeFullCorePairSignedMoment_conjugate f q T _ _ 1 hg
    _ = unionPairFibre B (fun p => (J p).val)
      ((originalPiece B hc l F hS hD z hz).point ''
        intrinsicInterior (originalPiece B hc l F hS hD z hz).model)
      f q T := actual_cut_native_signed_pair_moment_eq_union_fibre B hc h l F hS hD z hz _ hJ f q T
    _ = _ := congrArg (fun U => unionPairFibre B (fun p => (J p).val) U f q T) hImage

open Classical in
/-- One ascertained value per literal actual rooted union record. With
`φ = id` this is the signed total, and with `φ = abs` the total variation. -/
def nativePairCarrierMoment (h : DeckRegularity B.surface)
    (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ C ∈ ((pairCatalogue B T).image J).image (carrierRecord B hc l β SP),
    φ (nativeFullCorePairSignedMoment f q T (starGroup B hc l β h C))

open Classical in
theorem native_pair_carrier_moment_eq_sum (h : DeckRegularity B.surface)
    (hJ : ∀ p : IntersectingPair B, ∃ P : SupportingPieceData B {p.val.1.val,p.val.2.val},
      P.piece.point '' intrinsicInterior P.piece.model = (J p).val)
    (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ) :
    nativePairCarrierMoment B hc l β SP J h f q T φ = pairCarrierFibreMoment B hc SP J f q T φ := by
  classical
  rw [nativePairCarrierMoment, pairCarrierFibreMoment,
    Finset.sum_image (carrierRecord_injective B hc l β SP).injOn]
  let V : CarrierImage B hc SP → Set B.surface.Point := Subtype.val
  rw [show (pairCatalogue B T).image (fun p => (J p).val) =
    ((pairCatalogue B T).image J).image V by simp only [Finset.image_image,Function.comp_def,V],
    Finset.sum_image (show Function.Injective V from Subtype.val_injective).injOn]
  exact Finset.sum_congr rfl (fun Y _ =>
    congrArg φ (native_pair_carrier_record_value B hc l β SP J h hJ Y f q T))

theorem native_pair_carrier_signed_eq (f q : ℝ → ℝ) (T : ℝ) :
    pairCarrierFibreMoment B hc SP J f q T id = intersectingPairSum B f q T := by
  classical
  unfold pairCarrierFibreMoment
  exact (intersectingPairSum_eq_sum_unionPairFibre B (fun p => (J p).val) f q T).symm

private theorem abs_primitiveWeight_le (f : ℝ → ℝ) (T : ℝ) (γ : B.curves.Primitive) :
    |primitiveWeight B f T γ| ≤ primitiveWeight B (fun x => |f x|) T γ := by
  unfold primitiveWeight
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  have hl : 0 ≤ B.curves.length γ := (B.curves.representative γ).period_pos.le
  have hS : 0 ≤ Real.sinh ((j : ℝ)*B.curves.length γ/2) := Real.sinh_nonneg_iff.mpr (by positivity)
  simp only [abs_div,abs_mul,abs_of_nonneg hl,abs_of_nonneg hS,le_refl]

theorem native_pair_carrier_variation_le (f q : ℝ → ℝ) (T : ℝ) :
    pairCarrierFibreMoment B hc SP J f q T abs ≤
      intersectingPairSum B (fun x => |f x|) (fun x => |q x|) T := by
  classical
  rw [pairCarrierFibreMoment, intersectingPairSum_eq_sum_unionPairFibre B (fun p => (J p).val)]
  refine Finset.sum_le_sum (fun Y _ => ?_)
  unfold unionPairFibre
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro p _
  rw [abs_mul]
  exact mul_le_mul (abs_primitiveWeight_le B f T _) (abs_primitiveWeight_le B q T _)
    (abs_nonneg _) (primitiveWeight_nonnegative B _ T (fun y => abs_nonneg (f y)) _)

end ActualSurface

set_option maxHeartbeats 3200000 in
-- The measurable readout combines the dependent carrier and WP probability families.
open Classical in
/-- On the original WP source the signed rooted-record total is measurable
and integrable. Even the sum of the absolute values of the individual rooted
records, normalized as in the second moment, has outer expectation O(1/g). -/
theorem actual_native_pair_rooted_wp_bound
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (Top : MulticurveTopology.{u, v, w, z} G H) (hc : CompleteAmbient A)
    {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (S : ClassicalBorderedSlices W)
    (T ell U : ℝ) (hT : 0 ≤ T) (hell : 0 < ell) (hLU : ell ≤ U) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 3 ≤ N ∧ ∀ (g n : ℕ) (_hst : WP.Stable g n), N ≤ g →
      (n : ℝ)/(g : ℝ) ∈ Icc ell U →
      ∃ (SP : ∀ X : G.Moduli g n (fun _ => 0), SupportingPieceClassics (A.model g n X) (hc g n X))
        (J : ∀ X, IntersectingPair (A.model g n X) →
          CarrierImage (A.model g n X) (hc g n X) (SP X)),
        (∀ X (p : IntersectingPair (A.model g n X)),
          let L := (A.model g n X).curves.length p.val.1.val +
            (A.model g n X).curves.length p.val.2.val
          ∃ Q : SupportingPieceData (A.model g n X) {p.val.1.val,p.val.2.val},
            Q.piece.point '' intrinsicInterior Q.piece.model = (J X p).val ∧
            Q.piece.model.surface.area univ ≤ ENNReal.ofReal (2*L) ∧
            boundaryLength Q.piece.boundary ≤ 2*L) ∧
        ∀ (f q : ℝ → ℝ) (b₀ b₁ : ℝ), 0 ≤ b₀ → 0 ≤ b₁ → Measurable f → Measurable q →
          (∀ x, |f x| ≤ b₀) → (∀ x, |q x| ≤ b₁) →
          let R := fun (φ : ℝ → ℝ) (X : G.Moduli g n (fun _ => 0)) =>
            pairCarrierFibreMoment (A.model g n X) (hc g n X) (SP X) (J X) f q T φ
          (∀ X, R id X = intersectingPairSum (A.model g n X) f q T) ∧
          Measurable (R id) ∧ Integrable (R id) (wpProbability G g n) ∧
          (∫⁻X, ENNReal.ofReal (R abs X) ∂wpProbability G g n) ≤
            ENNReal.ofReal (C*b₀*b₁*(g : ℝ)) ∧
          (∫⁻X, ENNReal.ofReal (R abs X / (g : ℝ)^2) ∂wpProbability G g n) ≤
            ENNReal.ofReal (C*b₀*b₁/(g : ℝ)) := by
  classical
  obtain ⟨C,N,hC,hN,hUpper⟩ :=
    actual_intersecting_pair_wp_positive_compact A Top hc W S T ell U hT hell hLU
  refine ⟨C,N,hC,hN,?_⟩
  intro g n hst hg hr
  have hAll (X : G.Moduli g n (fun _ => 0)) :=
    exists_intersecting_pair_carriers (A.model g n X) (hc g n X)
      (chosenWPLift W g n hst X)
  choose SP J hJ using hAll
  refine ⟨SP,J,hJ,?_⟩
  intro f q b₀ b₁ hb₀ hb₁ hf hq hbF hbQ R
  have hRead (X : G.Moduli g n (fun _ => 0)) : R id X = intersectingPairSum (A.model g n X) f q T :=
    native_pair_carrier_signed_eq _ _ (SP X) (J X) f q T
  have hReadFun : R id = fun X => intersectingPairSum (A.model g n X) f q T := funext hRead
  have hm := actual_intersectingPairSum_measurable SB hst f q hf hq T
  have hSigned := hUpper g n hst hg hr f q b₀ b₁ hb₀ hb₁ hf hq hbF hbQ
  have hIntegrable : Integrable (R id) (wpProbability G g n) := by
    rw [hReadFun]
    refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Real.norm_eq_abs,lt_top_iff_ne_top] using hSigned.trans_lt ENNReal.ofReal_lt_top
  let Q (X : G.Moduli g n (fun _ => 0)) :=
    intersectingPairSum (A.model g n X) (fun y => |f y|) (fun y => |q y|) T
  have hQ (X : G.Moduli g n (fun _ => 0)) : 0 ≤ Q X := by
    dsimp only [Q]
    rw [intersectingPairSum_eq_pairCatalogue]
    exact Finset.sum_nonneg (fun p _ => mul_nonneg
      (primitiveWeight_nonnegative _ _ T (fun x => abs_nonneg (f x)) p.val.1.val)
      (primitiveWeight_nonnegative _ _ T (fun x => abs_nonneg (q x)) p.val.2.val))
  have hComp (X : G.Moduli g n (fun _ => 0)) : R abs X ≤ |Q X| := by
    rw [abs_of_nonneg (hQ X)]
    exact native_pair_carrier_variation_le _ _ (SP X) (J X) f q T
  have hVar : (∫⁻X, ENNReal.ofReal (R abs X) ∂wpProbability G g n) ≤
      ENNReal.ofReal (C*b₀*b₁*(g : ℝ)) := by
    refine (lintegral_mono (fun X => ENNReal.ofReal_le_ofReal (hComp X))).trans ?_
    exact hUpper g n hst hg hr _ _ b₀ b₁ hb₀ hb₁ hf.abs hq.abs
      (fun x => (abs_abs (f x)).trans_le (hbF x)) (fun x => (abs_abs (q x)).trans_le (hbQ x))
  refine ⟨hRead,hReadFun ▸ hm,hIntegrable,hVar,?_⟩
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hG2 := sq_pos_of_pos hg0
  calc
    _ = (∫⁻X, ENNReal.ofReal (R abs X) ∂wpProbability G g n) / ENNReal.ofReal ((g : ℝ)^2) := by
      simp_rw [ENNReal.ofReal_div_of_pos hG2,div_eq_mul_inv]
      rw [lintegral_mul_const']
      exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hG2).ne'
    _ ≤ ENNReal.ofReal (C*b₀*b₁*(g : ℝ)) / ENNReal.ofReal ((g : ℝ)^2) := by gcongr
    _ = ENNReal.ofReal (C*b₀*b₁/(g : ℝ)) := by
      rw [← ENNReal.ofReal_div_of_pos hG2]
      congr 1
      field_simp [hg0.ne']

end WP.V5.NSSecond
