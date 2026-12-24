import Papers.WP.Proof.Local.SurfaceRooting.Conjugacy
import Papers.WP.Proof.Local.SurfaceRooting.SourceLaw
import Papers.WP.Proof.Local.BorderedSource.NativeFamily
import Papers.WP.Proof.Local.ActualSupportFunctor.RegularityBorel
import Papers.WP.Proof.Local.WeilPetersson.MarkedChartSection

/-! Borel descent of the actual area-and-angle root law on the all-cusp
Fricke quotient. The law is invariant under the one simultaneous conjugacy,
so no measurable selection of unrooted covering coordinates is needed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

universe u v w
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.SurfaceRooting
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.ActualCutFibres WP.V5.ActualSupportRegularity
open WP.V5.Local.WeilPetersson.Classical

section ZeroFace
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
  (I : BorderedWP.ZeroSliceIdentification P)

private def zeroCuspFace : LengthFace n (univ : Set (Fin n)) :=
  ⟨fun _ => 0, fun _ => ⟨fun _ => rfl, fun hn => (hn (mem_univ _)).elim⟩⟩

/-- The literal represented subgroup of the all-cusp Fricke face. The
cofinite evidence comes from the original classification of that face. -/
def cofiniteZeroFaceGroup (rho : TotalRepresentation P (univ : Set (Fin n))) :
    CofiniteSurfaceGroup := by
  refine ⟨(totalRepresentedCoreGroup P rho).val, ?_⟩
  have hL : rho.val.1.val = (fun _ => 0) := funext fun i => (rho.val.1.property i).1 (mem_univ i)
  have hZero : BorderedWP.MixedAdmissible P (fun _ => 0) rho.val.2 := hL ▸ rho.property
  exact ((I.admissible_iff rho.val.2).mp hZero).cofinite

private theorem measurable_cofiniteZeroFaceGroup :
    @Measurable (TotalRepresentation P (univ : Set (Fin n))) CofiniteSurfaceGroup
      (borel (TotalRepresentation P (univ : Set (Fin n)))) inferInstance
      (cofiniteZeroFaceGroup P I) := by
  have h := totalGroupMapBorel_proved P (univ : Set (Fin n))
  change @Measurable (TotalRepresentation P (univ : Set (Fin n))) _
    (borel (TotalRepresentation P (univ : Set (Fin n)))) inferInstance
    (fun rho => totalRepresentedCoreGroup P rho) at h
  exact (measurable_subtype_coe.comp h).subtype_mk

/-- The measure-valued root observable is well defined on the actual
unmarked all-cusp moduli quotient. -/
def totalCuspRootLaw : TotalModuli P (univ : Set (Fin n)) → Measure SurfaceGroup :=
  Quot.lift (fun rho => surfaceFrameLaw (cofiniteZeroFaceGroup P I rho)) (by
    intro rho sigma h
    obtain ⟨_,a,_,c,hc⟩ := h
    apply surfaceFrameLaw_conjugate _ _ c⁻¹
    exact range_conjugacy_of_precomposition rho.val.2 sigma.val.2 a c hc)

theorem measurable_totalCuspRootLaw : Measurable (totalCuspRootLaw P I) := by
  have hQ := totalQuotientBorel_of_classical P (univ : Set (Fin n))
  change MeasurableSpace.map
    (fun rho : TotalRepresentation P (univ : Set (Fin n)) =>
      (Quot.mk _ rho : TotalModuli P (univ : Set (Fin n)))) _ = _ at hQ
  change @Measurable (TotalModuli P (univ : Set (Fin n))) (Measure SurfaceGroup)
    (borel (TotalModuli P (univ : Set (Fin n)))) inferInstance (totalCuspRootLaw P I)
  rw [← hQ]
  change @Measurable (TotalRepresentation P (univ : Set (Fin n))) (Measure SurfaceGroup)
    (borel (TotalRepresentation P (univ : Set (Fin n)))) inferInstance
    (fun rho => surfaceFrameLaw (cofiniteZeroFaceGroup P I rho))
  exact measurable_surfaceFrameLaw.comp (measurable_cofiniteZeroFaceGroup P I)

/-- Restrict the same measure-valued Borel law to the original fixed
zero-length moduli slice. -/
def zeroFrickeRootLaw : BorderedWP.Moduli P (fun _ => 0) → Measure SurfaceGroup :=
  totalCuspRootLaw P I ∘ moduliSlice P (zeroCuspFace (n := n))

theorem measurable_zeroFrickeRootLaw : Measurable (zeroFrickeRootLaw P I) :=
  (measurable_totalCuspRootLaw P I).comp (measurable_moduliSlice P (zeroCuspFace (n := n)))

end ZeroFace

section SameSource
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs} (D : ClassicalBorderedTypeSource S)

private theorem rootLaw_eq_of_conjugated_mem (Γ Δ : CofiniteSurfaceGroup) (q : PSL2)
    (hq : ∀ a : PSL2, a ∈ Deck Γ.val ↔ q*a*q⁻¹ ∈ Deck Δ.val) :
    surfaceFrameLaw Δ = surfaceFrameLaw Γ := by
  symm
  apply surfaceFrameLaw_conjugate _ _ q
  ext a
  change a ∈ (Deck Γ.val).map (MulAut.conj q).toMonoidHom ↔ a ∈ Deck Δ.val
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (hq b).mp hb
  · intro ha
    let b := q⁻¹*a*q
    have hb : q*b*q⁻¹ = a := by dsimp [b]; group
    exact ⟨b,(hq b).mpr (show q*b*q⁻¹ ∈ Deck Δ.val by rwa [hb]),hb⟩

/-- The Fricke Borel kernel reads precisely the area-and-angle root law of
the original ambient WP surface, even for a pointwise change of gauge. -/
theorem zeroFrickeRootLaw_eq_source (X : G.Moduli g n (fun _ => 0)) :
    zeroFrickeRootLaw S.referencePeripheral D.family.zero
      ((D.toOriginal (fun _ => 0) (fun _ => le_rfl)).symm X) =
        surfaceFrameLaw (B.cofiniteGroup g n hs X) := by
  let E := D.toOriginal (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨Y,rfl⟩ := E.surjective X
  rw [E.symm_apply_apply]
  refine Quot.inductionOn Y ?_
  intro rho
  let Γ := B.cofiniteGroup g n hs (E (BorderedWP.toModuli rho))
  let σ : TotalRepresentation S.referencePeripheral (univ : Set (Fin n)) :=
    ⟨(zeroCuspFace (n := n),rho.val),rho.property⟩
  change surfaceFrameLaw (cofiniteZeroFaceGroup S.referencePeripheral D.family.zero σ) =
    surfaceFrameLaw Γ
  have hSame := BorderedWP.zero_same_labelled_source S D.family rho
  have hE := congrFun D.zero_toOriginal (BorderedWP.toModuli rho)
  change E (BorderedWP.toModuli rho) = BorderedWP.zeroToOriginal S D.family (BorderedWP.toModuli rho) at hE
  rw [← hE] at hSame
  obtain ⟨q,hq,_⟩ := hSame
  exact rootLaw_eq_of_conjugated_mem _ _ q hq

section CuspedChartBorel

attribute [local instance] totalRepresentationMeasurable totalRepresentationBorel

private def rawZeroToMarked (I : BorderedWP.ZeroSliceIdentification S.referencePeripheral)
    (ρ : TotalRepresentation S.referencePeripheral (univ : Set (Fin n))) :
    MarkedRepresentation S.referencePeripheral :=
  ⟨ρ.val.2, (I.admissible_iff _).mp (all_zero_face ρ.val.1 ▸ ρ.property)⟩

/-- The actual rooted probability descends from the raw all-cusp Fricke
space to the original WP moduli by its own finite orbifold charts. Only
raw Fricke standard-Borel regularity is consumed. -/
theorem measurable_sourceSurfaceLaw_of_cusped_charts
    (I : BorderedWP.ZeroSliceIdentification S.referencePeripheral) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => surfaceFrameLaw (B.cofiniteGroup g n hs X)) := by
  let P₀ := S.referencePeripheral
  let Q (ρ : TotalRepresentation P₀ (univ : Set (Fin n))) :=
    forgetMarking P₀ (toMarkedClass (rawZeroToMarked I ρ))
  have hQ : Measurable Q := by
    apply Continuous.measurable
    exact (continuous_forgetMarking P₀).comp
      (continuous_quot_mk.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hSurj : Function.Surjective Q := by
    intro X
    refine Quot.inductionOn X (fun ρ => ?_)
    exact ⟨⟨(zeroFace n,ρ.val),(I.admissible_iff _).mpr ρ.property⟩,rfl⟩
  have hRead (ρ : TotalRepresentation P₀ (univ : Set (Fin n))) :
      surfaceFrameLaw (cofiniteZeroFaceGroup P₀ I ρ) =
        surfaceFrameLaw (B.cofiniteGroup g n hs (S.moduli (Q ρ))) := by
    obtain ⟨q,hq,_⟩ := S.sameSource (rawZeroToMarked I ρ)
    exact rootLaw_eq_of_conjugated_mem _ _ q hq
  let _ := raw_fricke_standard_borel P₀ (univ : Set (Fin n))
  let _ := countablySeparated_unmarked_of_charts P₀ S.markingAction S.fn S.moduli S.charts
  have hBorel := hQ.map_measurableSpace_eq hSurj
  let Root (X : UnmarkedClass P₀) := surfaceFrameLaw (B.cofiniteGroup g n hs (S.moduli X))
  have hRoot : Measurable Root := by
    change @Measurable (UnmarkedClass P₀) (Measure SurfaceGroup) (unmarkedClassMeasurable P₀)
      inferInstance Root
    rw [← hBorel]
    change Measurable (fun ρ : TotalRepresentation P₀ (univ : Set (Fin n)) =>
      surfaceFrameLaw (B.cofiniteGroup g n hs (S.moduli (Q ρ))))
    simp_rw [← hRead]
    exact measurable_surfaceFrameLaw.comp (measurable_cofiniteZeroFaceGroup P₀ I)
  simpa only [Root,Function.comp_def,S.moduli.apply_symm_apply] using hRoot.comp S.moduli.symm.measurable

end CuspedChartBorel

include D in
/-- Measurability on the original WP moduli from the true Fricke quotient.
The proof never uses measurability of the supplied unrooted deck map. -/
theorem measurable_sourceSurfaceLaw_of_fricke :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => surfaceFrameLaw (B.cofiniteGroup g n hs X)) := by
  exact measurable_sourceSurfaceLaw_of_cusped_charts D.family.zero

/-- The same original WP bind can be computed directly with the Borel
Fricke kernel. The probability source and ambient root law are unchanged. -/
theorem surfaceRootedWPLaw_eq_fricke :
    surfaceRootedWPLaw B g n hs =
      (wpProbability G g n).bind (fun X => zeroFrickeRootLaw S.referencePeripheral D.family.zero
        ((D.toOriginal (fun _ => 0) (fun _ => le_rfl)).symm X)) := by
  unfold surfaceRootedWPLaw
  simp_rw [zeroFrickeRootLaw_eq_source D]

/-- The existing rooting-measurability interface follows from the native
Fricke data, independently of the measurability proof for the chosen gauge. -/
theorem sourceRootingMeasurability_of_fricke
    (W0 : ClassicalWPSource B) (S0 : ClassicalBorderedSlices W0) : SourceRootingMeasurability B where
  read g n hs X := measurable_readModelFrame (B.group g n hs X)
  family g n hs := by
    have hm := (Measure.measurable_map (fun Γ : SurfaceGroup => Γ.val) measurable_subtype_coe).comp
      (measurable_sourceSurfaceLaw_of_fricke (S0.typeSource g n hs))
    simpa only [Function.comp_def,surfaceFrameLaw_map_val] using hm

end SameSource
end WP.V5.Local.SurfaceRooting
