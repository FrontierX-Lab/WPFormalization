import Papers.WP.Proof.Geometry.ActualGlobalCollarFactor.LocallyFinite
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveAxis

/-! The original old-core collar multiplier is read from the actual local
primitive deck, its physical translation length, and its displacement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.GlobalCollarFactor
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open PrimitiveAxisBridge Axial Axial.Classification Axial.PrimitiveRoots Axial.Uniqueness
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.RelativeCollar
open WP.V5.Spectral.CollarInflation WP.V5.Spectral.ModifiedArea WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicCusps

/-- The physical length of the constant-distance parallel, expressed using
only the translation length and the displacement at the visible old point. -/
def visibleCircumference (ell d : ℝ) : ℝ :=
  ell * (Real.sqrt ((Real.cosh d - 1) / 2) / Real.sinh (ell / 2))

private theorem visibleCircumference_in_fermi_coordinates (A : SL(2,ℝ))
    (hA : 2 < |Matrix.trace A.val|) (r s : ℝ) :
    let ell := translationLength A
    let z := conjugator A hA • fermiPoint r s
    visibleCircumference ell (dist z (A • z)) = oldFermiDensity ell r := by
  intro ell z
  have hell : 0 < ell := translationLength_pos A hA
  have hs : 0 < Real.sinh (ell/2) := Real.sinh_pos_iff.mpr (half_pos hell)
  have hd : Real.cosh (dist z (A • z)) =
      1 + 2 * (Real.sinh (ell/2))^2 * (Real.cosh r)^2 := by
    dsimp only [z,ell]
    rw [displacement_via_conjugator A hA, inv_smul_smul,
      ← translationLength_eq_traceLength A hA, fermi_diagonal_cosh_displacement]
  rw [visibleCircumference, hd, show
    (1 + 2 * (Real.sinh (ell/2))^2 * (Real.cosh r)^2 - 1)/2 =
      (Real.sinh (ell/2) * Real.cosh r)^2 by ring,
    Real.sqrt_sq (mul_nonneg hs.le (Real.cosh_pos r).le),oldFermiDensity]
  field_simp

private theorem actual_inverse_displacement (A : SL(2,ℝ)) (z : ℍ) :
    dist z (A⁻¹ • z) = dist z (A • z) := by
  rw [← (isometry_smul ℍ A).dist_eq z (A⁻¹ • z),smul_inv_smul,dist_comm]

private theorem actual_conjugate_displacement (A B : SL(2,ℝ)) (z : ℍ) :
    dist (B • z) ((B * A * B⁻¹) • (B • z)) = dist z (A • z) := by
  simp only [mul_smul, inv_smul_smul, (isometry_smul ℍ B).dist_eq]

section ActualGroup
variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- A visible actual primitive hyperbolic deck of short period whose six-b
buffer contains the lift determines the exact global old-core multiplier. -/
theorem groupGlobalFactor_eq_of_visible_primitive (A : G)
    (hA : 2 < |Matrix.trace (A : SL(2,ℝ)).val|)
    (hPrim : ∀ B : G, ∀ k : ℕ, 2 ≤ k → B ^ k ≠ A)
    (hShort : translationLength (A : SL(2,ℝ)) ≤ collarDelta) (z : ℍ)
    (hBuffer : visibleCircumference (translationLength (A : SL(2,ℝ)))
      (dist z ((A : SL(2,ℝ)) • z)) ≤ 6 * collarB) :
    let f := visibleCircumference (translationLength (A : SL(2,ℝ)))
      (dist z ((A : SL(2,ℝ)) • z))
    groupGlobalFactor G (OrbitSurface.projection G z) = (inflatedDensity collarB f / f)^2 := by
  let u := primitiveAxis G A hA hPrim
  let c := Classes.classOf G u
  let T := classDeck G c
  have hc : Classes.length G c = translationLength (A : SL(2,ℝ)) := by
    rw [Classes.length_classOf]
    rfl
  have hTc : translationLength (T : SL(2,ℝ)) = translationLength (A : SL(2,ℝ)) :=
    (classDeck_length G c).trans hc
  have hRel := Classes.relation_symm G
    ((Classes.class_eq_iff G _ _).mp (Classes.class_representative G (Classes.classOf G u)))
  obtain ⟨B,hB⟩ := conjugateOrInverse_pullback G hRel
  have hZ : dist ((B : SL(2,ℝ)) • z) ((T : SL(2,ℝ)) • ((B : SL(2,ℝ)) • z)) =
      dist z ((A : SL(2,ℝ)) • z) := by
    rcases hB with h | h
    · have ht : T = B * A * B⁻¹ := by
        simpa only [T,classDeck,c,u,primitiveAxis,MulEquiv.symm_apply_apply] using h
      rw [ht]
      exact actual_conjugate_displacement A B z
    · have ht : T = B * A⁻¹ * B⁻¹ := by
        simpa only [T,classDeck,c,u,primitiveAxis,MulEquiv.symm_apply_apply] using h
      rw [ht]
      exact (actual_conjugate_displacement (A : SL(2,ℝ))⁻¹ B z).trans (actual_inverse_displacement A z)
  let ell := translationLength (T : SL(2,ℝ))
  let P := conjugator (T : SL(2,ℝ)) (classDeck_hyperbolic G c)
  let e := physicalFermiHomeomorph ell (translationLength_pos _ (classDeck_hyperbolic G c)).ne'
  let w := e.symm (P⁻¹ • ((B : SL(2,ℝ)) • z))
  have hPoint : P • fermiPoint w.1 (ell * w.2) = (B : SL(2,ℝ)) • z := by
    change P • e w = (B : SL(2,ℝ)) • z
    rw [e.apply_symm_apply,smul_inv_smul]
  have hProj : actualFermiMap G P ell w = OrbitSurface.projection G z := by
    change OrbitSurface.projection G (P • fermiPoint w.1 (ell * w.2)) = _
    rw [hPoint]
    exact OrbitSurface.projection_smul G B z
  have hF := visibleCircumference_in_fermi_coordinates
    (T : SL(2,ℝ)) (classDeck_hyperbolic G c) w.1 (ell * w.2)
  change visibleCircumference ell (dist (P • fermiPoint w.1 (ell * w.2))
    ((T : SL(2,ℝ)) • (P • fermiPoint w.1 (ell * w.2)))) = oldFermiDensity ell w.1 at hF
  rw [hPoint,hZ] at hF
  have hWidth : oldFermiDensity ell w.1 ≤ 6 * collarB := by
    rw [← hF]
    change visibleCircumference (translationLength (T : SL(2,ℝ))) _ ≤ _
    rwa [hTc]
  have hcShort : Classes.length G c ≤ collarDelta := hc.symm ▸ hShort
  have hq : OrbitSurface.projection G z ∈ classBufferedRegion G c := ⟨w,hWidth,hProj⟩
  change groupGlobalFactor G (OrbitSurface.projection G z) = _
  rw [groupGlobalFactor_eq_single G c hcShort _ hq,← hProj]
  have hFactor := groupRelativeFactor_actual_point G c hcShort w.1 w.2 hWidth
  change groupRelativeFactor G c (actualFermiMap G P ell w) = _ at hFactor
  rw [hFactor, ← hF]
  rw [show ell = translationLength (A : SL(2,ℝ)) from hTc]

/-- Any nontrivial actual multiplier has a visible primitive witness at the
specified lift of the root. The witness uses that lift, with no new choice of
frame imposed on the two surfaces. -/
theorem exists_visible_primitive_of_groupGlobalFactor_ne_one (z : ℍ)
    (hne : groupGlobalFactor G (OrbitSurface.projection G z) ≠ 1) :
    ∃ A : G,
      2 < |Matrix.trace (A : SL(2,ℝ)).val| ∧
      (∀ B : G, ∀ k : ℕ, 2 ≤ k → B ^ k ≠ A) ∧
      translationLength (A : SL(2,ℝ)) ≤ collarDelta ∧
      visibleCircumference (translationLength (A : SL(2,ℝ)))
        (dist z ((A : SL(2,ℝ)) • z)) ≤ 6 * collarB ∧
      dist z ((A : SL(2,ℝ)) • z) < 1 / 2 := by
  classical
  let q := OrbitSurface.projection G z
  have hC : ∃ c : Classes.Primitive G, Classes.length G c ≤ collarDelta ∧ q ∈ classBufferedRegion G c := by
    by_contra! h
    exact hne (groupGlobalFactor_eq_one_outside G q h)
  obtain ⟨c,hc,hq⟩ := hC
  let A := classDeck G c
  have hShort := (classDeck_length G c).trans_le
    hc
  obtain ⟨w,hw,hq⟩ := hq
  let y := conjugator (A : SL(2,ℝ)) (classDeck_hyperbolic G c) •
    fermiPoint w.1 (translationLength (A : SL(2,ℝ)) * w.2)
  obtain ⟨B,hZ⟩ := (OrbitSurface.projection_eq_iff G y z).mp hq
  let T : G := B * A * B⁻¹
  have hTrace : Matrix.trace (T : SL(2,ℝ)).val = Matrix.trace (A : SL(2,ℝ)).val :=
    trace_conjugate (A : SL(2,ℝ)) (B : SL(2,ℝ))
  have hLen : translationLength (T : SL(2,ℝ)) = translationLength (A : SL(2,ℝ)) :=
    translationLength_conjugate (A : SL(2,ℝ)) (B : SL(2,ℝ))
  have hZ' : (B : SL(2,ℝ)) • y = z := hZ
  have hd : dist z ((T : SL(2,ℝ)) • z) = dist y ((A : SL(2,ℝ)) • y) := by
    rw [← hZ']
    exact actual_conjugate_displacement A B y
  have hw' : oldFermiDensity (translationLength (A : SL(2,ℝ))) w.1 ≤ 6 * collarB := hw
  refine ⟨T,?_,primitive_conjugate B A (classDeck_primitive G c),hLen.trans_le hShort,?_,?_⟩
  · rw [hTrace]
    exact classDeck_hyperbolic G c
  · rw [hLen,hd]
    exact (visibleCircumference_in_fermi_coordinates (A : SL(2,ℝ))
      (classDeck_hyperbolic G c) w.1 (translationLength (A : SL(2,ℝ)) * w.2)).trans_le hw'
  · rw [hd]
    exact hyperbolic_buffer_small_displacement (A : SL(2,ℝ)) (classDeck_hyperbolic G c) w.1
      (translationLength (A : SL(2,ℝ)) * w.2) (hShort.trans collarDelta_lt_half.le) hw'

end ActualGroup

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance readoutDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance readoutFree : IsCancelSMul C.lift.group ℍ := C.free

theorem globalFactor_eq_of_visible_primitive (A : C.lift.group)
    (hA : 2 < |Matrix.trace (A : SL(2,ℝ)).val|)
    (hPrim : ∀ B : C.lift.group, ∀ k : ℕ, 2 ≤ k → B ^ k ≠ A)
    (hShort : translationLength (A : SL(2,ℝ)) ≤ collarDelta) (z : ℍ)
    (hBuffer : visibleCircumference (translationLength (A : SL(2,ℝ)))
      (dist z ((A : SL(2,ℝ)) • z)) ≤ 6 * collarB) :
    let f := visibleCircumference (translationLength (A : SL(2,ℝ)))
      (dist z ((A : SL(2,ℝ)) • z))
    globalFactor C (OrbitSurface.projection C.lift.group z) = (inflatedDensity collarB f / f)^2 := by
  rw [← groupGlobalFactor_eq_globalFactor C]
  exact groupGlobalFactor_eq_of_visible_primitive _ A hA hPrim hShort z hBuffer

theorem exists_visible_primitive_of_globalFactor_ne_one (z : ℍ)
    (hne : globalFactor C (OrbitSurface.projection C.lift.group z) ≠ 1) :
    ∃ A : C.lift.group,
      2 < |Matrix.trace (A : SL(2,ℝ)).val| ∧
      (∀ B : C.lift.group, ∀ k : ℕ, 2 ≤ k → B ^ k ≠ A) ∧
      translationLength (A : SL(2,ℝ)) ≤ collarDelta ∧
      visibleCircumference (translationLength (A : SL(2,ℝ)))
        (dist z ((A : SL(2,ℝ)) • z)) ≤ 6 * collarB ∧
      dist z ((A : SL(2,ℝ)) • z) < 1 / 2 := by
  rw [← groupGlobalFactor_eq_globalFactor C] at hne
  exact exists_visible_primitive_of_groupGlobalFactor_ne_one _ z hne

end WP.V5.Spectral.GlobalCollarFactor
