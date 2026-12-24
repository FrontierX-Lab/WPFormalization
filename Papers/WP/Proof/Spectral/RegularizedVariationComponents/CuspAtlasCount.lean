import Papers.WP.Proof.Geometry.ActualCompleteFiniteType
import Papers.WP.Proof.Spectral.Cusps.CuspSplit
import Papers.WP.Proof.Geometry.HoroballPeriodStrip

/-! A width-one atlas label determines an actual primitive parabolic
class. Injectivity is proved using its genuine disjoint physical tails;
the cusp count is not an extra normal-premise field. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.CuspAtlasCount
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
variable (C : Cusps.CuspAtlas Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem generator_inFrame (j : Fin C.count) :
    inFrame (C.scaling j) (C.generator j) = unipotent 1 ∨
      inFrame (C.scaling j) (C.generator j) = -unipotent 1 := by
  have hp : parabolicA 1 = unipotent 1 := rfl
  have hn : Cusps.minusIdentity * parabolicA 1 = -unipotent 1 := by
    apply Subtype.ext
    change (!![-1, 0; 0, -1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      -!![1, 1; 0, 1]
    ext i k
    fin_cases i <;> fin_cases k <;>
      norm_num [Cusps.minusIdentity, parabolicA, unipotent, Matrix.mul_apply, Fin.sum_univ_two]
  unfold inFrame
  rw [C.conjugacy j]
  cases h : C.positiveSign j
  · right
    simp only [Bool.false_eq_true, reduceIte, hn]
    group
  · left
    simp only [reduceIte, hp]
    group

theorem generator_primitive (j : Fin C.count) : C.generator j ∈ primitiveParabolics Γ := by
  let P := C.scaling j
  let Γ' := conjugatedGroup Γ P
  let instDiscreteFrame : DiscreteTopology Γ' := conjugatedGroup_discrete Γ P
  let instFreeFrame : IsCancelSMul Γ' ℍ := conjugatedGroup_free Γ P
  let e := toFrameEquiv Γ P
  let g := e (C.generator j)
  have hg : (g : SL(2, ℝ)) = unipotent 1 ∨ (g : SL(2, ℝ)) = -unipotent 1 :=
    generator_inFrame Γ C j
  obtain ⟨d, q, m, hq, hm, _hd, hdact, hprim, hroot, hparam, _hshifts, _hcent⟩ :=
    exists_positive_parabolic_generator Γ' g 1 zero_lt_one hg
  have hmone : m = 1 := by
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    have hmreal : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hqlt : q < 1 := by nlinarith
    let y := C.height j + 1
    have hy : 0 < y := by dsimp [y]; linarith [C.height_pos j]
    let z := Cusps.upperPoint 0 ⟨y, hy⟩
    let a : Γ := e.symm d
    have ha : (a : SL(2, ℝ)) • (P • z) = P • (q +ᵥ z) := by
      rw [show (a : SL(2, ℝ)) • (P • z) = P • ((d : SL(2, ℝ)) • z) from
        original_action_in_frame Γ P d z, hdact]
    let p0 : Cusps.Cylinder (C.height j) :=
      ⟨(0, y), ⟨by norm_num, by dsimp [y]; linarith⟩⟩
    let pq : Cusps.Cylinder (C.height j) := ⟨(q, y), ⟨⟨hq.le, hqlt⟩, by dsimp [y]; linarith⟩⟩
    have hpoint : q +ᵥ z = Cusps.upperPoint q ⟨y, hy⟩ := by
      apply UpperHalfPlane.ext
      simp [z, Cusps.upperPoint, UpperHalfPlane.coe_vadd]
    have hproj : Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j) pq =
        Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j) p0 := by
      have hh := OrbitSurface.projection_smul Γ a (P • z)
      change OrbitSurface.projection Γ ((a : SL(2, ℝ)) • (P • z)) = _ at hh
      rw [ha, hpoint] at hh
      exact hh
    have hz := congrArg (fun p : Cusps.Cylinder (C.height j) => p.val.1) (C.injective j hproj)
    change q = 0 at hz
    linarith
  have hdg : d = g := by simpa only [hmone, pow_one] using hroot.symm
  have hgne : g ≠ 1 := by
    intro he
    have hh := signed_unipotent_action g 1 hg UpperHalfPlane.I
    rw [he] at hh
    have hr := congrArg UpperHalfPlane.re hh
    norm_num at hr
  refine ⟨?_, ?_, ?_⟩
  · intro he
    exact hgne (by simp [g, he])
  · rw [← trace_inFrame (C.scaling j) (C.generator j)]
    exact signed_unipotent_abs_trace _ 1 (generator_inFrame Γ C j)
  · intro a k hk he
    apply hprim (e a) k hk
    rw [← map_pow, he, hdg]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem cuspRegion_subset_tail (j : Fin C.count) (e : ℝ) (he : 0 < e)
    (hheight : C.height j ≤ 1 / (2 * Real.sinh e)) :
    cuspRegion Γ e (C.generator j) ⊆
      range (Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j)) := by
  have hp := projection_image_cuspPeriodStrip Γ (C.generator j) (C.scaling j) 1 e
    one_ne_zero he (generator_inFrame Γ C j)
  intro x hx
  change x ∈ OrbitSurface.projection Γ '' displacementRegion (C.generator j) e at hx
  rw [← hp] at hx
  obtain ⟨_z, ⟨w, hw, rfl⟩, rfl⟩ := hx
  have hw' : w.re ∈ Ico (0 : ℝ) 1 ∧ 1 / (2 * Real.sinh e) < w.im := by
    simpa only [horoballStrip, mem_ofPred_eq, abs_one] using hw
  let p : Cusps.Cylinder (C.height j) :=
    ⟨(w.re, w.im), hw'.1, hheight.trans_lt hw'.2⟩
  refine ⟨p, ?_⟩
  have hwc : Cusps.upperPoint w.re ⟨w.im, w.im_pos⟩ = w := by
    apply UpperHalfPlane.ext
    exact Complex.re_add_im (w : ℂ)
  change OrbitSurface.projection Γ (C.scaling j • Cusps.upperPoint w.re ⟨w.im, _⟩) = _
  rw [hwc]

def cuspClass (j : Fin C.count) : ParabolicCuspClass Γ :=
  Quotient.mk (parabolicCuspSetoid Γ) ⟨C.generator j, generator_primitive Γ C j⟩

theorem cuspClass_injective : Function.Injective (cuspClass Γ C) := by
  intro i j hij
  by_contra hne
  have hc := (parabolicCuspClass_eq_iff Γ
    ⟨C.generator i, generator_primitive Γ C i⟩
    ⟨C.generator j, generator_primitive Γ C j⟩).mp hij
  let Y := max (C.height i) (C.height j) + 1
  have hY : 0 < Y := by dsimp [Y]; linarith [le_max_left (C.height i) (C.height j), C.height_pos i]
  let e := Real.arsinh (1 / (2 * Y))
  have he : 0 < e := Real.arsinh_pos_iff.mpr (by positivity)
  have hy : 1 / (2 * Real.sinh e) = Y := by
    dsimp [e]
    rw [Real.sinh_arsinh]
    field_simp
  have hi : C.height i ≤ 1 / (2 * Real.sinh e) := by
    rw [hy]
    dsimp [Y]
    linarith [le_max_left (C.height i) (C.height j)]
  have hj : C.height j ≤ 1 / (2 * Real.sinh e) := by
    rw [hy]
    dsimp [Y]
    linarith [le_max_right (C.height i) (C.height j)]
  let w := Cusps.upperPoint 0 ⟨Y + 1, by linarith⟩
  have hw : w ∈ horoball 1 e := by
    change |(1 : ℝ)| / (2 * Real.sinh e) < w.im
    rw [abs_one, hy]
    simp [w, Cusps.upperPoint]
  have hp : OrbitSurface.projection Γ (C.scaling i • w) ∈
      cuspRegion Γ e (C.generator i) := by
    refine ⟨C.scaling i • w, ?_, rfl⟩
    rw [displacementRegion_horoball (C.scaling i) (C.generator i) 1 e he
      (generator_inFrame Γ C i)]
    exact ⟨w, hw, rfl⟩
  have hpj : OrbitSurface.projection Γ (C.scaling i • w) ∈
      cuspRegion Γ e (C.generator j) := by
    rw [← cuspRegion_eq_of_conjugate_or_inverse Γ e (C.generator i) (C.generator j) hc]
    exact hp
  exact Set.disjoint_left.mp (C.disjoint i j hne)
    (cuspRegion_subset_tail Γ C i e he hi hp) (cuspRegion_subset_tail Γ C j e he hj hpj)

theorem count_le_cuspNumber (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    C.count ≤ CompleteFiniteType.cuspNumber Γ := by
  let instFiniteCusps : Finite (ParabolicCuspClass Γ) := finite_parabolicCuspClass Γ hf
  simpa only [Nat.card_fin, CompleteFiniteType.cuspNumber] using
    Nat.card_le_card_of_injective (cuspClass Γ C) (cuspClass_injective Γ C)

theorem count_le_three_negativeEuler (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    C.count ≤ 3 * CompleteFiniteType.negativeEuler Γ hf := by
  have hc := count_le_cuspNumber Γ C hf
  have he := CompleteFiniteType.negativeEuler_eq Γ hf
  have hp := CompleteFiniteType.negativeEuler_pos Γ hf
  omega

end WP.V5.Stage1.RegularizedHeat.CuspAtlasCount
