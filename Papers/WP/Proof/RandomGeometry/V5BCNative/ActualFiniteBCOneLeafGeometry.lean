import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCCofiniteCuspMarking
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCOneLeafMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootCuspCount
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Local.GenuineCutModuli.ParabolicFrameOrientation
import Papers.WP.Proof.Local.WeilPetersson.ActualParabolicOrientation
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive

/-! The original one-leaf developing surface has the same positively
labelled cofinite markings as the actual WP trinion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Function Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open InfiniteAreaClassLaw OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.MarkedReference WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel.CompleteFiniteType WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ActualCuspCountProof WP.V5.GenuineChildCut

/-- The very same deck of the one-leaf BC realization is cofinite. -/
def actualBCOneLeafCofinite (F : ClassicalFiniteGeometrySource) : CofiniteSurfaceGroup := by
  let D := (F.realize ⟨actualBCOneLeafTree,actualBCOneLeafTree_strict⟩).geometry
  refine ⟨actualGroup D.atlas D.holonomy,?_⟩
  unfold IsCofinite
  rw [actual_finite_developing_area D]
  let A₀ := ENNReal.ofReal (2 * Real.pi * (actualBCOneLeafTree.1.numLeaves : ℝ))
  change A₀ ≠ 0 ∧ A₀ ≠ ⊤
  have hA₀ : A₀ = ENNReal.ofReal (2 * Real.pi * 1) := by
    dsimp only [A₀]
    rw [show actualBCOneLeafTree.1.numLeaves = 1 from rfl,Nat.cast_one]
  rw [hA₀]
  exact ⟨(by positivity : 0 < ENNReal.ofReal (2 * Real.pi * 1)).ne', ENNReal.ofReal_ne_top⟩

private def actual_bc_one_leaf_reference_homeomorph (F : ClassicalFiniteGeometrySource)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (D : ReferencePants R P 0) :
    OrbitSurface R.val ≃ₜ OrbitSurface (actualBCOneLeafCofinite F).val := by
  let V := F.realize ⟨actualBCOneLeafTree,actualBCOneLeafTree_strict⟩
  let T := actualBCOneLeafCofinite F
  let l := classicalLift (Deck R.val) R.val.property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let hR := actual_reference_native_finite_area R l
  have hRG := actual_reference_geometricGenus R l hR P D
  have hRN : cuspNumber l.group = 3 := actual_cuspClass_card R.val l P
  have kR : WP.Geometry.HyperbolicModel.OrbitSurface l.group ≃ₜ finiteTypeModel 0 3 := by
    rw [← hRG, ← hRN]
    exact finiteTypeHomeomorph l.group hR
  let k : SL2Lift (Deck T.val) := finiteAtlasLift V.geometry.atlas V.geometry.holonomy
  let : DiscreteTopology k.group := lift_discrete (Deck T.val) k
  let : IsCancelSMul (Deck T.val) ℍ := native_free_of_torsionFree (Deck T.val) T.val.property.2
  let : IsCancelSMul k.group ℍ := lift_free (Deck T.val) k
  let hT := actual_finite_lifted_finite_area V.geometry
  obtain ⟨hTG, hTN⟩ := actual_finite_BC_genus_and_cusp_number V.geometry
  have hTN' : cuspNumber k.group = 3 := hTN
  have kT : WP.Geometry.HyperbolicModel.OrbitSurface k.group ≃ₜ finiteTypeModel 0 3 := by
    rw [← hTG, ← hTN']
    exact finiteTypeHomeomorph k.group hT
  exact (liftHomeomorph R.val l).symm.trans
    (kR.trans (kT.symm.trans (liftHomeomorph T.val k)))

private theorem label_positive_in_atlas {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) :
    PositiveParabolicPSL (C.peripheral.generator j : PSL2) := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  rw [C.generator_eq,← C.lift.projects]
  exact positiveParabolicPSL_of_unit_frame _ _
    (WP.V5.Stage1.CuspFourier.atlas_generator_signed_frame C.lift.group C.atlas (C.labels j))

private theorem atlas_positive_inverse_exclusion {a : PSL2} (ha : PositiveParabolicPSL a) :
    ¬ PositiveParabolicPSL a⁻¹ := by
  intro hi
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨P,hP⟩ := positiveParabolicPSL_unit_frame A ha
  have hAi : PositiveParabolicPSL (QuotientGroup.mk A⁻¹ : PSL2) := by
    change PositiveParabolicPSL ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) A⁻¹)
    rw [map_inv]
    exact hi
  obtain ⟨Q,hQ⟩ := positiveParabolicPSL_unit_frame A⁻¹ hAi
  have hSign := signed_parabolic_frames_conjugate_same_sign P Q A⁻¹ A⁻¹ 1 (-1) 1 (by norm_num)
    (signed_parabolic_frame_inverse P A 1 hP) hQ (by simp)
  norm_num at hSign

variable {Ppsi : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ppsi}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}

theorem actual_one_leaf_marked_subsingleton {R : CofiniteSurfaceGroup}
    {P : PeripheralSystem R.val 3} {D : ReferencePants R P 0} (F : ClassicalFNCoordinates D) :
    Subsingleton (MarkedClass P) := by
  have : IsEmpty (Fin (WP.V5.Local.Statements.pantsDimension 0 3)) := by
    rw [show WP.V5.Local.Statements.pantsDimension 0 3 = 0 by decide]
    infer_instance
  exact ⟨fun x y => F.chart.injective (Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)))⟩

/-- The literal trinion deck and its three prescribed cusp generators
match the WP source at every point, with one orientation-preserving conjugator. -/
theorem actual_one_leaf_BC_labelled_WP_geometry (F : ClassicalFiniteGeometrySource)
    {hs : WP.Stable 0 3} (W : ClassicalWPTypeSource B 0 3 hs)
    (X : G.Moduli 0 3 (fun _ => 0)) :
    let V := F.realize ⟨actualBCOneLeafTree,actualBCOneLeafTree_strict⟩
    ∃ a : PSL2,
      (∀ g : PSL2, g ∈ Deck (B.group 0 3 hs X) ↔
        a * g * a⁻¹ ∈ holonomyGroup V.geometry.atlas) ∧
      ∀ j : Fin 3, ∃ b : PSL2, b ∈ holonomyGroup V.geometry.atlas ∧
        a * ((W.sourceCusps X).peripheral.generator j : PSL2) * a⁻¹ =
          b * (V.cusps.peripheral.generator j : PSL2) * b⁻¹ := by
  let V := F.realize ⟨actualBCOneLeafTree,actualBCOneLeafTree_strict⟩
  let T := actualBCOneLeafCofinite F
  obtain ⟨E,ρ,hE,hLabel⟩ := exists_bc_labelled_cofinite_marking W.reference T
    W.referencePeripheral V.cusps
    (actual_bc_one_leaf_reference_homeomorph F W.reference W.referencePeripheral W.pants)
  obtain ⟨Y,hY⟩ := W.moduli.surjective X
  obtain ⟨σ,rfl⟩ := Quot.exists_rep Y
  have : Subsingleton (MarkedClass W.referencePeripheral) :=
    actual_one_leaf_marked_subsingleton W.fn
  have hX : W.moduli (toUnmarkedClass ρ) = X := by
    have hEq := congrArg (forgetMarking W.referencePeripheral)
      (Subsingleton.elim (toMarkedClass ρ) (toMarkedClass σ))
    exact (congrArg W.moduli hEq).trans hY
  have hS := W.sameSource ρ
  rw [hX] at hS
  obtain ⟨a,ha,hSource⟩ := hS
  have hRange : ρ.val.hom.range = Deck T.val := by
    ext g
    constructor
    · rintro ⟨d,rfl⟩
      rw [hE d]
      exact (E d).property
    · intro hg
      obtain ⟨d,hd⟩ := E.surjective ⟨g,hg⟩
      exact ⟨d,(hE d).trans (congrArg Subtype.val hd)⟩
  refine ⟨a,fun g => ?_,?_⟩
  · rw [ha g,hRange]
    rfl
  intro j
  obtain ⟨d,hd⟩ := hSource j
  have hPos : PositiveParabolicPSL (ρ.val.hom (W.referencePeripheral.generator j)) := by
    apply (positiveParabolicPSL_iff_of_conj (a := ρ.val.hom (W.referencePeripheral.generator j))
      (b := ((W.sourceCusps X).peripheral.generator j : PSL2)) ?_).mpr
      (label_positive_in_atlas (W.sourceCusps X) j)
    apply isConj_iff.mpr
    refine ⟨a⁻¹ * ρ.val.hom d,?_⟩
    rw [hd]
    group
  obtain ⟨c,hc | hc⟩ := hLabel j
  · let b := E d * c⁻¹
    refine ⟨b,b.property,?_⟩
    have hc' := congrArg (Subtype.val : Deck T.val → PSL2) hc
    change (V.cusps.peripheral.generator j : PSL2) =
      (c : PSL2) * (E (W.referencePeripheral.generator j) : PSL2) * (c : PSL2)⁻¹ at hc'
    rw [hd,hE d,hE (W.referencePeripheral.generator j),hc']
    change _ = ((E d : PSL2) * (c : PSL2)⁻¹) * _ * (((E d : PSL2) * (c : PSL2)⁻¹)⁻¹)
    group
  · exfalso
    apply atlas_positive_inverse_exclusion hPos
    apply (positiveParabolicPSL_iff_of_conj (a := (ρ.val.hom (W.referencePeripheral.generator j))⁻¹)
      (b := (V.cusps.peripheral.generator j : PSL2)) ?_).mpr (label_positive_in_atlas V.cusps j)
    apply isConj_iff.mpr
    refine ⟨c,?_⟩
    rw [hE]
    exact (congrArg (Subtype.val : Deck T.val → PSL2) hc).symm

end WP.V5.Brownian.BC.FiniteForestGeometry
