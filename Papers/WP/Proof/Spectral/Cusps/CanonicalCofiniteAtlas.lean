import Papers.WP.Proof.Spectral.Cusps.CuspSplit
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary

/-! The native cofinite cusp atlas is constructed from the primitive
parabolic classes on the actual quotient. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.Cusps
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private def atlasHeight : ℝ := 1 / (2 * Real.sinh (1 / 8))

private theorem atlasHeight_pos : 0 < atlasHeight :=
  div_pos zero_lt_one (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by norm_num)))

private def stripLift (p : Cylinder atlasHeight) : ℍ :=
  upperPoint p.val.1 ⟨p.val.2,atlasHeight_pos.trans p.property.2⟩

@[simp] private theorem stripLift_real (p : Cylinder atlasHeight) :
    (stripLift p).re = p.val.1 := by simp [stripLift,upperPoint]

@[simp] private theorem stripLift_imaginary (p : Cylinder atlasHeight) :
    (stripLift p).im = p.val.2 := by simp [stripLift,upperPoint]

private theorem range_stripLift :
    range stripLift = horoballStrip |(1:ℝ)| (|(1:ℝ)| / (2 * Real.sinh (1 / 8))) := by
  rw [abs_one]
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    change (stripLift p).re ∈ Ico 0 1 ∧ atlasHeight < (stripLift p).im
    simpa only [stripLift_real,stripLift_imaginary] using p.property
  · intro hz
    change z.re ∈ Ico 0 1 ∧ atlasHeight < z.im at hz
    refine ⟨⟨(z.re,z.im),hz⟩,?_⟩
    apply UpperHalfPlane.ext_re_im <;> simp

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem range_tailMap_eq_strip (P : SL(2, ℝ)) :
    range (tailMap Γ P atlasHeight atlasHeight_pos) =
      OrbitSurface.projection Γ '' cuspPeriodStrip P 1 (1 / 8) := by
  change range (OrbitSurface.projection Γ ∘ (fun z : ℍ => P • z) ∘ stripLift) = _
  rw [range_comp,range_comp,range_stripLift,cuspPeriodStrip]

private theorem tailMap_injective_of_primitive (P : SL(2, ℝ)) (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ)
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    Function.Injective (tailMap Γ P atlasHeight atlasHeight_pos) := by
  intro a b he
  have ha (p : Cylinder atlasHeight) : P • stripLift p ∈ cuspPeriodStrip P 1 (1 / 8) := by
    refine ⟨stripLift p,?_ ,rfl⟩
    rw [← range_stripLift]
    exact mem_range_self _
  have h := projection_injOn_cuspPeriodStrip Γ γ hγ.1 hγ.2.1 hγ.2.2 P 1 (1 / 8)
      one_ne_zero (by norm_num) (by norm_num) hP (ha a) (ha b) he
  have hc := (isometry_smul ℍ P).injective h
  apply Subtype.ext
  apply Prod.ext
  · simpa only [stripLift_real] using congrArg UpperHalfPlane.re hc
  · simpa only [stripLift_imaginary] using congrArg UpperHalfPlane.im hc

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem atlas_periodOne (P : SL(2, ℝ)) (γ : Γ)
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (x : ℝ) (y : {y : ℝ // 0 < y}) :
    horocyclePoint Γ P (x + 1) y = horocyclePoint Γ P x y := by
  have h := framed_parabolic_zpow P (γ : SL(2, ℝ)) 1 hP (1:ℤ) (upperPoint x y)
  have hU : (1:ℝ) +ᵥ upperPoint x y = upperPoint (x + 1) y := by
    apply UpperHalfPlane.ext_re_im <;> simp [upperPoint,add_comm]
  simp only [zpow_one,Int.cast_one,one_mul,hU] at h
  change OrbitSurface.projection Γ (P • upperPoint (x + 1) y) = _
  rw [← h]
  exact OrbitSurface.projection_smul Γ γ _

/-- Prescribed positive unit-width frames of the original primitive cusp classes
give a cofinite atlas with those exact deck generators and labels. -/
def cofiniteCuspAtlasOfUnitFrames (hf : OrbitSurface.area Γ univ ≠ ⊤)
    {n : ℕ} (e : Fin n ≃ ParabolicCuspClass Γ)
    (γ : Fin n → primitiveParabolics Γ) (P : Fin n → SL(2, ℝ))
    (hC : ∀ j, Quotient.mk (parabolicCuspSetoid Γ) (γ j) = e j)
    (hP : ∀ j, inFrame (P j) (γ j).val = unipotent 1 ∨
      inFrame (P j) (γ j).val = -unipotent 1) : CuspAtlas Γ := by
  let sign (j : Fin (n)) : Bool :=
    decide (inFrame (P j) (γ j).val = unipotent 1)
  have hNeg : minusIdentity * parabolicA 1 = -unipotent 1 := by
    apply Subtype.ext
    change (!![-1, 0; 0, -1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      -!![1, 1; 0, 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  have hRange (j : Fin (n)) :
      range (tailMap Γ (P j) atlasHeight atlasHeight_pos) =
        cuspClassRegionAt Γ (1/8) (e j) := by
    rw [range_tailMap_eq_strip, projection_image_cuspPeriodStrip Γ (γ j).val _
      1 (1/8) one_ne_zero (by norm_num) (hP j)]
    change cuspClassRegionAt Γ (1/8) (Quotient.mk (parabolicCuspSetoid Γ) (γ j)) = _
    rw [hC j]
  refine {
    count := n
    scaling := fun j => P j
    generator := fun j => (γ j).val
    positiveSign := sign
    conjugacy := ?_
    stabilizer := ?_
    periodOne := fun j => atlas_periodOne Γ _ _ (hP j)
    height := fun _ => atlasHeight
    height_pos := fun _ => atlasHeight_pos
    injective := fun j => tailMap_injective_of_primitive Γ _ _ (γ j).property (hP j)
    disjoint := ?_
    core := deepParabolicTruncation Γ (1/8)
    compact_core := isCompact_deepParabolicTruncation Γ hf (1/8) (by norm_num)
    exterior := ?_}
  · intro j
    have hReframe : (γ j).val.val =
        P j * inFrame (P j) (γ j).val * (P j)⁻¹ := by
      unfold inFrame
      group
    by_cases h : inFrame (P j) (γ j).val = unipotent 1
    · have hSign : sign j = true := decide_eq_true h
      rw [hSign]
      simpa only [reduceIte,show parabolicA 1 = unipotent 1 from rfl,h] using hReframe
    · have hSign : sign j = false := decide_eq_false h
      have hn := (hP j).resolve_left h
      rw [hSign]
      simpa only [Bool.false_eq_true,reduceIte,hNeg,hn] using hReframe
  · intro j a
    constructor
    · exact upper_in_frame_is_power Γ _ _ a (γ j).property (hP j)
    · rintro ⟨m,rfl⟩
      have hh := signed_inFrame_zpow_in_cusp_frame (P j) (γ j).val 1 one_ne_zero (hP j) m
      change inFrame (P j) ↑((γ j).val ^ m) 1 0 = 0
      rw [Subgroup.coe_zpow]
      rcases hh with hh | hh
      · rw [hh]
        rfl
      · rw [hh]
        exact neg_zero
  · intro i j hij
    rw [hRange i,hRange j]
    exact (cuspClassClosedTails_pairwiseDisjoint Γ (1/8) (by norm_num) (by norm_num)
      (e.injective.ne hij)).mono subset_closure subset_closure
  · simp_rw [hRange]
    rw [deepParabolicTruncation, Set.sdiff_compl, Set.univ_inter,
      parabolicThinPart_eq_cuspClassRegions]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨e.symm c,by simpa only [e.apply_symm_apply] using hc⟩
    · rintro ⟨j,hj⟩
      exact ⟨e j,hj⟩

/-- The original cofinite quotient has an actual width-one atlas, with one
primitive class per chart and an actual compact complementary core. -/
def canonicalCuspAtlas (hf : OrbitSurface.area Γ univ ≠ ⊤) : CuspAtlas Γ := by
  classical
  let : Finite (ParabolicCuspClass Γ) := finite_parabolicCuspClass Γ hf
  let : Fintype (ParabolicCuspClass Γ) := Fintype.ofFinite _
  let e := (Fintype.equivFin (ParabolicCuspClass Γ)).symm
  choose γ P hC hP using exists_unit_cusp_class_frame Γ
  exact cofiniteCuspAtlasOfUnitFrames Γ hf e (γ ∘ e) (P ∘ e)
    (fun j => hC (e j)) (fun j => hP (e j))

/-- The constructed atlas count is the number of original primitive
parabolic classes. The compact case gives count zero. -/
theorem canonicalCuspAtlas_count (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    (canonicalCuspAtlas Γ hf).count = Nat.card (ParabolicCuspClass Γ) := by
  let : Finite (ParabolicCuspClass Γ) := finite_parabolicCuspClass Γ hf
  let : Fintype (ParabolicCuspClass Γ) := Fintype.ofFinite _
  change Fintype.card (ParabolicCuspClass Γ) = Nat.card (ParabolicCuspClass Γ)
  exact (Nat.card_eq_fintype_card (α := ParabolicCuspClass Γ)).symm

end WP.V5.Task2.CriticalMoving.Cusps
