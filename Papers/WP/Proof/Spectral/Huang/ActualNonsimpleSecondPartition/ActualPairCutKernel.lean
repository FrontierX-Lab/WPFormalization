import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutFibre
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairQuotientScalar

/-! Signed original full-core pair weights and their genuine WP fibre. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.WordLines WP.V5.Local.JointSupport
open WP.V5.Local.SupportConjugation WP.V5.Stage1.CoherentLift
open WP.V5.CutFullSupport WP.V5.ActualCutFibres WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups ENNReal

open scoped Classical in
def signedPairLengthWeight (f g : ℝ → ℝ) (T : ℝ) (x : ℝ × ℝ) : ℝ :=
  weightAtLength f T x.1 * weightAtLength g T x.2

open scoped Classical in
private theorem measurable_signedPairLengthWeight (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g) (T : ℝ) :
    Measurable (signedPairLengthWeight f g T) :=
  ((measurable_weightAtLength f hf T).comp measurable_fst).mul
    ((measurable_weightAtLength g hg T).comp measurable_snd)

open scoped Classical in
/-- The positive and negative parts of the literal signed pair weight. -/
def nativeFullCorePairSignedMoment (f g : ℝ → ℝ) (T : ℝ) (Γ : CoreGroup) : ℝ :=
  (nativeFullCorePairLengthMoment T
    (fun x => ENNReal.ofReal (signedPairLengthWeight f g T x)) Γ).toReal -
    (nativeFullCorePairLengthMoment T
      (fun x => ENNReal.ofReal (-signedPairLengthWeight f g T x)) Γ).toReal

open scoped Classical in
/-- The signed scalar on the same original unmarked total WP fibre. -/
def fullCorePairTotalSignedScalar {R : CofiniteSurfaceGroup} {n : ℕ}
    (ref : PeripheralSystem R.val n) (Z : Set (Fin n)) (f g : ℝ → ℝ) (T : ℝ)
    (X : TotalModuli ref Z) : ℝ :=
  (fullCorePairTotalScalar ref Z T
    (fun x => ENNReal.ofReal (signedPairLengthWeight f g T x)) X).toReal -
    (fullCorePairTotalScalar ref Z T
      (fun x => ENNReal.ofReal (-signedPairLengthWeight f g T x)) X).toReal

open scoped Classical in
theorem measurable_fullCorePairTotalSignedScalar {R : CofiniteSurfaceGroup} {n : ℕ}
    (ref : PeripheralSystem R.val n) (Z : Set (Fin n)) (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g) (T : ℝ) :
    Measurable (fullCorePairTotalSignedScalar ref Z f g T) :=
  ((measurable_fullCorePairTotalScalar ref Z T _ (ENNReal.measurable_ofReal.comp
    (measurable_signedPairLengthWeight f g hf hg T))).ennreal_toReal).sub
    ((measurable_fullCorePairTotalScalar ref Z T _ (ENNReal.measurable_ofReal.comp
      (measurable_signedPairLengthWeight f g hf hg T).neg)).ennreal_toReal)

open scoped Classical in
theorem fullCorePairTotalSignedScalar_representation {R : CofiniteSurfaceGroup} {n : ℕ}
    (ref : PeripheralSystem R.val n) (Z : Set (Fin n)) (f g : ℝ → ℝ) (T : ℝ)
    (ρ : TotalRepresentation ref Z) :
    fullCorePairTotalSignedScalar ref Z f g T (Quot.mk _ ρ) =
      nativeFullCorePairSignedMoment f g T (totalRepresentedCoreGroup ref ρ) := rfl

open scoped Classical in
theorem nativeFullCorePairSignedMoment_conjugate (f g : ℝ → ℝ) (T : ℝ)
    (Γ Δ : CoreGroup) (C : PSL2)
    (hC : Γ.val.val.group.map (MulAut.conj C).toMonoidHom = Δ.val.val.group) :
    nativeFullCorePairSignedMoment f g T Γ = nativeFullCorePairSignedMoment f g T Δ := by
  unfold nativeFullCorePairSignedMoment
  rw [nativeFullCorePairLengthMoment_conjugate T _ Γ Δ C hC,
    nativeFullCorePairLengthMoment_conjugate T _ Γ Δ C hC]


set_option maxHeartbeats 2500000 in
-- The signed statistic compares the two finite nonnegative length moments.
open scoped Classical in
/-- Neither positive mass nor negative mass can be infinite on the
original bordered primitive catalogue. Their signed difference is the
literal finite weighted count of ordered jointly filling pairs. -/
theorem native_full_core_pair_signed_eq_intrinsic
    (B : BorderedGeometry.{u, v}) (h : DeckRegularity B.surface)
    (hCore : B.surface.domain = CoreCover.coreDomain (sourceDeck B.surface))
    (hi : (interior B.surface.domain).Nonempty) (f g : ℝ → ℝ) (T : ℝ) :
    nativeFullCorePairSignedMoment f g T (sourceCoreGroup B.surface h hCore hi) =
      ∑ q ∈ (pairCatalogue B T).filter (fun q => graphHullFillsDomain B.surface
        (carrier B ({q.val.1.val,q.val.2.val} : Finset B.curves.Primitive))),
      primitiveWeight B f T q.val.1.val * primitiveWeight B g T q.val.2.val := by
  unfold nativeFullCorePairSignedMoment nativeFullCorePairLengthMoment
  change (nativeFullCorePairIntegral T
      (fun p => ENNReal.ofReal
        (signedPairLengthWeight f g T (pslWaistLength p.1.2,pslWaistLength p.2)))
      (sourceCoreGroup B.surface h hCore hi)).toReal -
    (nativeFullCorePairIntegral T
      (fun p => ENNReal.ofReal
        (-signedPairLengthWeight f g T (pslWaistLength p.1.2,pslWaistLength p.2)))
      (sourceCoreGroup B.surface h hCore hi)).toReal = _
  rw [nativeFullCorePairIntegral_eq_original_bordered B h hCore hi T
    (fun x => ENNReal.ofReal (signedPairLengthWeight f g T x)),
    nativeFullCorePairIntegral_eq_original_bordered B h hCore hi T
      (fun x => ENNReal.ofReal (-signedPairLengthWeight f g T x))]
  simp_rw [← Finset.sum_filter]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  let x := primitiveWeight B f T q.val.1.val * primitiveWeight B g T q.val.2.val
  change (ENNReal.ofReal x).toReal - (ENNReal.ofReal (-x)).toReal = x
  by_cases hx : 0 ≤ x
  · rw [ENNReal.toReal_ofReal hx,
      ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx),ENNReal.toReal_zero,sub_zero]
  · have hx' := le_of_not_ge hx
    rw [ENNReal.ofReal_eq_zero.mpr hx',
      ENNReal.toReal_zero,ENNReal.toReal_ofReal (neg_nonneg.mpr hx'),zero_sub,neg_neg]

set_option maxHeartbeats 2500000 in
-- The source kernel transport elaborates the positive length slice and its moduli equivalence.
open scoped Classical in
/-- The same signed, measurable fibre integrates on the actual original
WP slice with exactly the same normalization as the genuine joint slice. -/
theorem actual_full_core_pair_signed_wp_slice_integral_eq
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {SB : SourceBundle A hc}
    {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource SB g n hs)
    (D : ClassicalBorderedTypeSource S) (f q : ℝ → ℝ) (hf : Measurable f) (hq : Measurable q)
    (T : ℝ) {Z : Set (Fin n)} (L : LengthFace n Z) (J : JointBorderedTypeSource D Z) :
    (∫ X : G.Moduli g n L.val, fullCorePairTotalSignedScalar S.referencePeripheral Z f q T
        (moduliSlice S.referencePeripheral L ((D.toOriginal L.val L.nonnegative).symm X))
        ∂G.wpMeasure g n L.val) =
      ∫ Y, fullCorePairTotalSignedScalar S.referencePeripheral Z f q T Y ∂J.kernel L := by
  let F := fullCorePairTotalSignedScalar S.referencePeripheral Z f q T
  let m := moduliSlice S.referencePeripheral L
  let e := D.toOriginal L.val L.nonnegative
  have hF := measurable_fullCorePairTotalSignedScalar S.referencePeripheral Z f q hf hq T
  have hm : Measurable m := measurable_moduliSlice S.referencePeripheral L
  have hF' : Measurable (fun X : G.Moduli g n L.val => F (m (e.symm X))) :=
    hF.comp (hm.comp e.symm.measurable)
  change (∫ X, F (m (e.symm X)) ∂G.wpMeasure g n L.val) = ∫ Y, F Y ∂J.kernel L
  rw [← D.measure_map L.val L.nonnegative,J.kernel_at,
    integral_map e.measurable.aemeasurable hF'.aestronglyMeasurable,
    integral_map hm.aemeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (fun Y => congrArg (F ∘ m) (e.symm_apply_apply Y)))

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
open scoped Classical in
local instance signedPairDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
open scoped Classical in
local instance signedPairFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z ∈ cutOpen l.group F)

local notation "Q" => originalPiece B hc l F hs hd z hz

open scoped Classical in
def originalPairCutCore : CoreGroup :=
  sourceCoreGroup (Q).model.surface
    (let hS := WP.V5.ActualCutFibre.actual_regularity (sourceGroup B.surface h) l F z
      (source_lift_finite_area B.surface hc l) hs hd hz
     ⟨hS.discrete,hS.torsionFree⟩)
    (native_is_core B hc h l F hs hd z hz)
    ⟨z,(pieceDomain_interior_eq_component l.group F z hz).symm.subset
      (mem_cutComponent l.group F z hz)⟩

set_option maxHeartbeats 2500000 in
-- This identifies the same intrinsic piece in the native core and ambient fibre.
open scoped Classical in
/-- The Borel WP signed scalar for this actual original cut has the exact
ambient union-carrier value under the original primitive weights. -/
theorem actual_cut_native_signed_pair_moment_eq_union_fibre
    (J : IntersectingPair B → Set B.surface.Point)
    (hJ : ∀ p : IntersectingPair B, ∃ P : SupportingPieceData B {p.val.1.val, p.val.2.val},
      P.piece.point '' intrinsicInterior P.piece.model = J p)
    (f g : ℝ → ℝ) (T : ℝ) :
    nativeFullCorePairSignedMoment f g T (originalPairCutCore B hc h l F hs hd z hz) =
      unionPairFibre B J ((Q).point '' intrinsicInterior (Q).model) f g T := by
  rw [originalPairCutCore,native_full_core_pair_signed_eq_intrinsic]
  exact actual_intrinsic_signed_pair_sum_eq_union_fibre B hc l F hs hd z hz J hJ f g T

set_option maxHeartbeats 2500000 in
-- The deck-coordinate rewrite elaborates the actual cut group and its configured lift.
open scoped Classical in
include h in
/-- The exact deck coordinates preserve the original signed cut fibre. -/
theorem actual_cut_signed_pair_core_value_eq_union_fibre
    (J : IntersectingPair B → Set B.surface.Point)
    (hJ : ∀ p : IntersectingPair B, ∃ P : SupportingPieceData B {p.val.1.val, p.val.2.val},
      P.piece.point '' intrinsicInterior P.piece.model = J p)
    (f g : ℝ → ℝ) (T : ℝ) (Γ : CoreGroup)
    (C : CoreCoordinateRealization (Q).model.surface Γ.val) :
    nativeFullCorePairSignedMoment f g T Γ =
      unionPairFibre B J ((Q).point '' intrinsicInterior (Q).model) f g T := by
  have hGroup :
      Γ.val.val.group.map (MulAut.conj C.coordinate).toMonoidHom =
        (originalPairCutCore B hc h l F hs hd z hz).val.val.group := by
    change _ = sourceDeck (Q).model.surface
    rw [sourceDeck, C.group_eq, Subgroup.comap_map_eq_self_of_injective pslToIsometryHom_injective]
  exact (nativeFullCorePairSignedMoment_conjugate f g T _ _ C.coordinate hGroup).trans
    (actual_cut_native_signed_pair_moment_eq_union_fibre B hc h l F hs hd z hz J hJ f g T)

set_option maxHeartbeats 2500000 in
-- The marked quotient uses the original represented core of the actual cut.
open scoped Classical in
include h in
/-- A genuine physical cut represented on its original WP slice has
this same ambient fibre. Its coordinate comparison uses the
standard original deck identification of the cut with that mark. -/
theorem actual_cut_signed_pair_marked_value_eq_union_fibre
    (J : IntersectingPair B → Set B.surface.Point)
    (hJ : ∀ p : IntersectingPair B, ∃ P : SupportingPieceData B {p.val.1.val, p.val.2.val},
      P.piece.point '' intrinsicInterior P.piece.model = J p)
    (f g : ℝ → ℝ) (T : ℝ)
    {R : CofiniteSurfaceGroup} {n : ℕ} (ref : PeripheralSystem R.val n) {Z : Set (Fin n)}
    (ρ : TotalRepresentation ref Z)
    (C : CoreCoordinateRealization (Q).model.surface (totalRepresentedCoreGroup ref ρ).val) :
    fullCorePairTotalSignedScalar ref Z f g T (Quot.mk _ ρ) =
      unionPairFibre B J ((Q).point '' intrinsicInterior (Q).model) f g T :=
  actual_cut_signed_pair_core_value_eq_union_fibre B hc h l F hs hd z hz J hJ f g T
    (totalRepresentedCoreGroup ref ρ) C

end WP.V5.NSSecond
