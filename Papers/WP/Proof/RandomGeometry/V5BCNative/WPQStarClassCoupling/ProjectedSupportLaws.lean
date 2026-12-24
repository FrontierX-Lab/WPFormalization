import Papers.WP.Proof.Geometry.ActualUnitCuspProjectedClassBorel
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedJointWindows

/-! The Borel projected observations on the actual finite and native
supported marks are the very same observations matched by the raw
finite–infinite coupling. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common VertexRoot RootPrefixGluing RootPrefixGeometry RootSourceAttachment
open FiniteUniformRootMark FiniteMarkedBorel InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.SurfaceRooting
open WP.V5.MeasuredGeometry WP.V5.Spectral.ActualFilledNormal WP.V5.Stage1
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel hiding OrbitSurface

local instance projectedGroupLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance projectedGroupLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

private abbrev SLOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface
open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- A jointly Borel family of the actual rooted compact windows. Every
projection satisfies the canonical geometric specification. -/
structure ActualProjectedReadout {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (l : ∀ a, SL2Lift (Deck (G a))) (root : A → ℍ) where
  projectionMap : ∀ a, SLOrbitSurface (l a).group → SLOrbitSurface (l a).group
  canonical : ∀ a, IsUnitCuspProjector (l a).group (projectionMap a)
  closedCore : ∀ a, IsClosed (range (projectionMap a))
  locallyFinite : ∀ a, IsLocallyFiniteMeasure ((area (l a).group).map (projectionMap a))
  measurable_window : ∀ R : ℝ≥0, Measurable (fun a => toCompactGHP
    (compactProjectedUnitWindow (l a).group (projectionMap a) (closedCore a) (locallyFinite a)
      (projection (l a).group (root a)) R))

open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- Exact compact class on the root-augmented core of the original surface. -/
def ActualProjectedReadout.window {A : Type*} [MeasurableSpace A] {G : A → SurfaceGroup}
    {l : ∀ a, SL2Lift (Deck (G a))} {root : A → ℍ}
    (D : ActualProjectedReadout G l root) (R : ℝ≥0) (a : A) : CompactGHP :=
  toCompactGHP (compactProjectedUnitWindow (l a).group (D.projectionMap a) (D.closedCore a) (D.locallyFinite a)
    (projection (l a).group (root a)) R)

private theorem actualProjectedReadout_nonempty {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (root : A → ℍ) (hRoot : Measurable root) :
    Nonempty (ActualProjectedReadout G l root) := by
  obtain ⟨P,T,hC,hLocal,hT,hCanonical,hArea,hBorel⟩ :=
    measurable_actual_projectedUnitWindow G hG l root hRoot
  exact ⟨⟨T,hCanonical,hC,hLocal,hBorel⟩⟩

/-- The canonical projected observations of the genuine finite marks. -/
def finiteProjectedReadout (F : ClassicalFiniteGeometrySource) :
    ActualProjectedReadout (markedGroup F) (finiteMarkedLift F) (developedPoint F) :=
  Classical.choice (actualProjectedReadout_nonempty (markedGroup F) (measurable_markedGroup F)
    (finiteMarkedLift F) (developedPoint F) (measurable_developedPoint F))

/-- Each original supported native group has a coherent real lift. The
certificate is stated on its actual effective subgroup. -/
def NativeSeedLiftExists (A : SupportedRealizations) : Prop :=
  ∀ d : SupportedSeed, ∃ σ : Deck (seedNativeGroup A d) →* SL(2, ℝ),
    ∀ γ : Deck (seedNativeGroup A d), (QuotientGroup.mk (σ γ) : PSL2) = (γ : PSL2)

theorem native_seed_lifts_exist (A : SupportedRealizations) : NativeSeedLiftExists A :=
  fun d => CoherentLift.Classical.exists_real_lifting_hom _ (seedNativeGroup A d).property.2

/-- This is the coherent lift selected by the original subgroup
constructor, with the existence proof supplied explicitly. -/
def seedNativeLiftOfExistence (A : SupportedRealizations) (h : NativeSeedLiftExists A)
    (d : SupportedSeed) : SL2Lift (Deck (seedNativeGroup A d)) :=
  CoherentLift.liftFromHom _ (h d).choose (h d).choose_spec

/-- Use the existing Borel projected readout on the same supported seed,
root and coherent subgroup. -/
def nativeProjectedReadoutOfExistence (A : SupportedRealizations) (h : NativeSeedLiftExists A) :
    ActualProjectedReadout (seedNativeGroup A) (seedNativeLiftOfExistence A h)
      (fun d : SupportedSeed => seedPoint d.val) :=
  Classical.choice (actualProjectedReadout_nonempty (seedNativeGroup A)
    (measurable_actualGroup_family (fun d : SupportedSeed => d.val) measurable_subtype_coe A)
    (seedNativeLiftOfExistence A h) (fun d : SupportedSeed => seedPoint d.val)
    (measurable_seedPoint.comp measurable_subtype_coe))

/-- The same canonical projected observations of the genuine native marks. -/
def nativeProjectedReadout (A : SupportedRealizations) :
    ActualProjectedReadout (seedNativeGroup A) (seedNativeLift A) (fun d : SupportedSeed => seedPoint d.val) :=
  Classical.choice (actualProjectedReadout_nonempty (seedNativeGroup A)
    (measurable_actualGroup_family (fun d : SupportedSeed => d.val) measurable_subtype_coe A)
    (seedNativeLift A) (fun d : SupportedSeed => seedPoint d.val)
    (measurable_seedPoint.comp measurable_subtype_coe))

/-- The explicit witness gives the original readout on every supported
sample, including the original window and Borel structure. -/
theorem nativeProjectedReadoutOfExistence_eq (A : SupportedRealizations) (h : NativeSeedLiftExists A) :
    nativeProjectedReadoutOfExistence A h = nativeProjectedReadout A := rfl

/-- The original supported native sources supply their private coherent
lift certificate and hence their canonical projected Borel readout. -/
theorem exists_native_projected_readout (A : SupportedRealizations) :
    ∃ h : NativeSeedLiftExists A, Nonempty (ActualProjectedReadout
      (seedNativeGroup A) (seedNativeLiftOfExistence A h) (fun d : SupportedSeed => seedPoint d.val)) :=
  ⟨native_seed_lifts_exist A, ⟨nativeProjectedReadoutOfExistence A (native_seed_lifts_exist A)⟩⟩

/-- The canonical Borel compact windows agree on a successful raw
sample, including at a root inside a removed cusp. -/
theorem actual_projected_compact_eq_of_raw_success_one_margin
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (A : SupportedRealizations) (p : CodeJoined) (r R : ℝ≥0)
    (hPos : 0 < (r : ℝ)) (hMargin : (R : ℝ)+1 ≤ (r : ℝ))
    (hp : ActualClassSmoothSuccess C F A r p)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (d : CompleteDecoration) (hd : p.2.1 = Sum.inr d) (hs : SeedSupport (attachSource d p.2.2)) :
    (finiteProjectedReadout F).window R ⟨p.1.1.1,hq⟩ =
      (nativeProjectedReadout A).window R ⟨attachSource d p.2.2,hs⟩ := by
  let q : StrictMarkedCode := ⟨p.1.1.1,hq⟩
  let s : SupportedSeed := ⟨attachSource d p.2.2,hs⟩
  let Γ := (finiteMarkedLift F q).group
  let Δ := (seedNativeLift A s).group
  let D := finiteProjectedReadout F
  let E := nativeProjectedReadout A
  obtain ⟨P,P',T,T',hT,hT',hC,hC',hCan,hCan',hArea,hArea',hEq⟩ :=
    actual_projected_window_isometry_of_raw_success_one_margin C F A p r hPos hp hq d hd hs
  have hf : T = D.projectionMap q := actual_unit_cusp_projector_unique Γ _ _ hCan (D.canonical q)
  have hg : T' = E.projectionMap s := actual_unit_cusp_projector_unique Δ _ _ hCan' (E.canonical s)
  subst T
  subst T'
  exact Quot.sound (hEq R hMargin)

/-- The canonical Borel compact windows agree on a successful raw
sample, including at a root inside a removed cusp. -/
theorem actual_projected_compact_eq_of_raw_success
    (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (A : SupportedRealizations) (p : CodeJoined) (r R : ℝ≥0)
    (hPos : 0 < (r : ℝ)) (hMargin : (R : ℝ)+2+unitCuspCut < (r : ℝ))
    (hp : ActualClassSmoothSuccess C F A r p)
    (hq : StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2)
    (d : CompleteDecoration) (hd : p.2.1 = Sum.inr d) (hs : SeedSupport (attachSource d p.2.2)) :
    (finiteProjectedReadout F).window R ⟨p.1.1.1,hq⟩ =
      (nativeProjectedReadout A).window R ⟨attachSource d p.2.2,hs⟩ := by
  exact actual_projected_compact_eq_of_raw_success_one_margin C F A p r R hPos
    (by linarith [unitCuspCut_pos]) hp hq d hd hs

end WP.V5.Brownian.BC.WPQStarClassCoupling
