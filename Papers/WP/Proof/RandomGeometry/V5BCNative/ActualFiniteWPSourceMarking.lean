import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCommonMarkedContinuity
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCCofiniteCuspMarking
import Papers.WP.Proof.Local.WeilPetersson.ReferenceActualTopology
import Papers.WP.Proof.Local.WeilPetersson.ActualParabolicOrientation
import Papers.WP.Proof.Local.GenuineCutModuli.ParabolicFrameOrientation
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive

/-! The fixed-shape finite geometry can be marked using the literal
reference group of the original Weil--Petersson source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.CoreMarking WP.V5.Local.MarkedReference
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.OpeningHead
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.CompleteFiniteType WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

namespace WP.V5.Brownian.BC.FiniteForestGeometry

variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ψ}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}

/-- The actual BC development and the original WP reference have the
same complete finite type, for every number of leaves. -/
def actualFiniteWPReferenceHomeomorph {t : FiniteTree}
    (R : FiniteRealization t) {hs : WP.Stable 0 (t.1.numLeaves + 2)}
    (W : ClassicalWPTypeSource B 0 (t.1.numLeaves + 2) hs) :
    OrbitSurface W.reference.val ≃ₜ OrbitSurface (openingOldReference R).val := by
  let l := classicalLift (Deck W.reference.val) W.reference.val.property.2
  let : DiscreteTopology l.group :=
    classicalLift_discrete (Deck W.reference.val) W.reference.val.property.2
  let : IsCancelSMul l.group ℍ :=
    classicalLift_free (Deck W.reference.val) W.reference.val.property.2
  let hR := W.reference_lift_area_ne_top l
  have hRG : geometricGenus l.group hR = 0 := W.reference_lift_genus l hR
  have hRN : cuspNumber l.group = t.1.numLeaves + 2 :=
    actual_cuspClass_card W.reference.val l W.referencePeripheral
  have kR : WP.Geometry.HyperbolicModel.OrbitSurface l.group ≃ₜ
      finiteTypeModel 0 (t.1.numLeaves + 2) :=
    (congrArg₂ finiteTypeModel hRG hRN) ▸ finiteTypeHomeomorph l.group hR
  let T := openingOldReference R
  let k : SL2Lift (Deck T.val) := finiteAtlasLift R.geometry.atlas R.geometry.holonomy
  let : DiscreteTopology k.group := lift_discrete (Deck T.val) k
  let : IsCancelSMul (Deck T.val) ℍ := native_free_of_torsionFree (Deck T.val) T.val.property.2
  let : IsCancelSMul k.group ℍ := lift_free (Deck T.val) k
  let hT := actual_finite_lifted_finite_area R.geometry
  obtain ⟨hTG,hTN⟩ := actual_finite_BC_genus_and_cusp_number R.geometry
  have hTN' : cuspNumber k.group = t.1.numLeaves + 2 := hTN
  have kT : WP.Geometry.HyperbolicModel.OrbitSurface k.group ≃ₜ
      finiteTypeModel 0 (t.1.numLeaves + 2) := by
    rw [←hTG,←hTN']
    exact finiteTypeHomeomorph k.group hT
  exact (liftHomeomorph W.reference.val l).symm.trans
    (kR.trans (kT.symm.trans (liftHomeomorph T.val k)))

private theorem physical_cusp_generator_positive {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) :
    PositiveParabolicPSL (C.peripheral.generator j : PSL2) := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  rw [C.generator_eq,←C.lift.projects]
  exact positiveParabolicPSL_of_unit_frame _ _
    (WP.V5.Stage1.CuspFourier.atlas_generator_signed_frame C.lift.group C.atlas (C.labels j))

private theorem positive_parabolic_inverse_excluded {a : PSL2} (ha : PositiveParabolicPSL a) :
    ¬PositiveParabolicPSL a⁻¹ := by
  intro hi
  obtain ⟨M,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨P,hP⟩ := positiveParabolicPSL_unit_frame M ha
  have hI : PositiveParabolicPSL (QuotientGroup.mk M⁻¹ : PSL2) := by
    change PositiveParabolicPSL ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) M⁻¹)
    rw [map_inv]
    exact hi
  obtain ⟨Q,hQ⟩ := positiveParabolicPSL_unit_frame M⁻¹ hI
  have h := signed_parabolic_frames_conjugate_same_sign P Q M⁻¹ M⁻¹ 1 (-1) 1
    (by norm_num) (signed_parabolic_frame_inverse P M 1 hP) hQ (by simp)
  norm_num at h

/-- The original WP reference admits an actual marking of every strict
finite development. Its deck isomorphism preserves positive cusp labels. -/
theorem exists_actual_finite_wp_reference_marking {t : FiniteTree}
    (R : FiniteRealization t) {hs : WP.Stable 0 (t.1.numLeaves + 2)}
    (W : ClassicalWPTypeSource B 0 (t.1.numLeaves + 2) hs) :
    ∃ (E : Deck W.reference.val ≃* Deck (openingOldReference R).val)
      (ρ : MarkedRepresentation W.referencePeripheral),
      (∀ a, ρ.val.hom a = (E a : PSL2)) ∧
      ∀ j, IsConj (E (W.referencePeripheral.generator j)) (R.cusps.peripheral.generator j) := by
  obtain ⟨E,ρ,hE,hLabels⟩ := exists_bc_labelled_cofinite_marking W.reference (openingOldReference R)
    W.referencePeripheral R.cusps (actualFiniteWPReferenceHomeomorph R W)
  obtain ⟨a,_,hSource⟩ := W.sameSource ρ
  refine ⟨E,ρ,hE,fun j => ?_⟩
  obtain ⟨d,hd⟩ := hSource j
  obtain ⟨c,hc | hc⟩ := hLabels j
  · exact isConj_iff.mpr ⟨c,hc.symm⟩
  exfalso
  have hPos : PositiveParabolicPSL (ρ.val.hom (W.referencePeripheral.generator j)) := by
    apply (positiveParabolicPSL_iff_of_conj (a := ρ.val.hom (W.referencePeripheral.generator j))
      (b := ((W.sourceCusps (W.moduli (toUnmarkedClass ρ))).peripheral.generator j : PSL2)) ?_).mpr
      (physical_cusp_generator_positive _ j)
    apply isConj_iff.mpr
    refine ⟨a⁻¹ * ρ.val.hom d,?_⟩
    rw [hd]
    group
  apply positive_parabolic_inverse_excluded hPos
  apply (positiveParabolicPSL_iff_of_conj (a := (ρ.val.hom (W.referencePeripheral.generator j))⁻¹)
    (b := (R.cusps.peripheral.generator j : PSL2)) ?_).mpr (physical_cusp_generator_positive _ j)
  apply isConj_iff.mpr
  refine ⟨c,?_⟩
  rw [hE]
  exact (congrArg (Subtype.val : Deck (openingOldReference R).val → PSL2) hc).symm

end WP.V5.Brownian.BC.FiniteForestGeometry
