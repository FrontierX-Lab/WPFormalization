import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCOneLeafGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCGeometrySource
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ActualPantsPeripheralIsotropy

/-! The original one-leaf code realizes the full actual WP law on the
three-labelled trinion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Filter
open scoped ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.Statements
open WP.V5.Local.BorderedWP.TraceCoordinates (actual_pants_peripheral_automorphism_inner)
open WP.External WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry Ppsi}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete} {hs : WP.Stable 0 3}

private theorem one_leaf_marked_chart_mass (W : ClassicalWPTypeSource B 0 3 hs) :
    markedFNMeasure W.fn univ = 1 := by
  let I := Fin (pantsDimension 0 3)
  have : IsEmpty I := by change IsEmpty (Fin 0); infer_instance
  have hPi : (volume : Measure (I → ℝ)) univ = 1 := by
    rw [volume_pi,Measure.pi_univ,Finset.univ_eq_empty,Finset.prod_empty]
  have hVol : (volume : Measure (FNCoordinateSpace 0 3)) univ = 1 := by
    change ((volume : Measure (I → ℝ)).prod (volume : Measure (I → ℝ))) univ = 1
    rw [← univ_prod_univ,Measure.prod_prod,hPi,one_mul]
  have hCone : fnPositiveCone 0 3 = univ := eq_univ_of_forall fun x i => isEmptyElim i
  have h := congrArg (fun μ : Measure (FNCoordinateSpace 0 3) => μ univ)
    (positiveCoordinateMeasure_map 0 3)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at h
  rw [markedFNMeasure,Measure.map_apply W.fn.chart.symm.continuous.measurable
    MeasurableSet.univ,preimage_univ]
  exact h.trans (by rw [hCone,Measure.restrict_univ,hVol])

/-- The cofinite chart's actual trinion WP mass is one, including the
stabilizer factor from its original oriented marking group. -/
theorem actual_cofinite_one_leaf_WP_mass (W : ClassicalWPTypeSource B 0 3 hs) :
    G.wpMeasure 0 3 (fun _ => 0) univ = 1 := by
  let P := W.referencePeripheral
  let M := W.markingGroup
  let C := W.markingAction
  let O := W.charts
  let : M.inner.Normal := M.inner_normal
  have hOne (x : MappingClass P M) : x = 1 := by
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective M.inner x
    apply (QuotientGroup.eq_one_iff b).mpr
    exact (M.inner_mem b).mpr (actual_pants_peripheral_automorphism_inner W.pants b.val
      ((M.geometric_mem b.val).mp b.property).1)
  have : Subsingleton (MappingClass P M) := ⟨fun x y => (hOne x).trans (hOne y).symm⟩
  have : Unique (actualStabilizer P C (O.centre 0)) :=
    ⟨⟨1⟩,fun x => Subsingleton.elim x 1⟩
  have : Subsingleton (MarkedClass P) := actual_one_leaf_marked_subsingleton W.fn
  have hU : O.domain 0 = univ := eq_univ_of_forall fun x =>
    (Subsingleton.elim (O.centre 0) x) ▸ O.centre_mem 0
  have hForget : Surjective (forgetMarking P) := by
    intro y
    obtain ⟨r,rfl⟩ := Quot.exists_rep y
    exact ⟨toMarkedClass r,rfl⟩
  have himage : quotientToModuli P W.moduli '' O.domain 0 = univ := by
    rw [hU,Set.image_univ]
    exact (W.moduli.surjective.comp hForget).range_eq
  have h := congrArg (fun μ : Measure (G.Moduli 0 3 (fun _ => 0)) => μ univ) (O.measure_eq 0)
  rw [himage,hU,Measure.restrict_univ,Measure.restrict_univ,Measure.smul_apply,
    Measure.map_apply (measurable_quotientToModuli P W.moduli) MeasurableSet.univ,preimage_univ,
    one_leaf_marked_chart_mass W] at h
  simpa [Nat.card_unique] using h

/-- The one-leaf BC dictionary on the original source. Both the literal
ordered cusp identifications and the unnormalized WP pushforward hold. -/
def actualClassicalBCOneLeafWPDictionary (F : ClassicalFiniteGeometrySource)
    (W : ClassicalWPTypeSource B 0 3 hs) : ClassicalFiniteWPDictionary B 1 hs W F where
  encode := fun _ => (actualBCOneLeafTree, 1)
  measurable_encode := measurable_const
  geometry_ae := Eventually.of_forall fun X => by
    refine ⟨actualBCOneLeafTree_strict,rfl,?_⟩
    simpa only [Fin.cast_refl,actual_one_leaf_labelMap,id] using
      actual_one_leaf_BC_labelled_WP_geometry F W X
  labelled_pushforward := by
    rw [Measure.map_const,actual_cofinite_one_leaf_WP_mass W,one_smul,actual_labelled_cell_one_leaf]

/-- The fully constructed one-leaf geometric coding and its actual WP law. -/
def actualBCOneLeafWPDictionary (W : ClassicalWPTypeSource B 0 3 hs) :
    ClassicalFiniteWPDictionary B 1 hs W actualClassicalFiniteGeometrySource :=
  actualClassicalBCOneLeafWPDictionary actualClassicalFiniteGeometrySource W

end WP.V5.Brownian.BC.FiniteForestGeometry
