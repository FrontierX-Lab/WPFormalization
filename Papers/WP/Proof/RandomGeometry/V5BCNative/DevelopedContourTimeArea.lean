import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedAbscissaTime
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedContourArcArea

/-! The original full-area contour readout on a developed red strip.
A time prefix is its exact horizontal cut, and its vertical tail has the
same exponential factor before and after restriction to that prefix. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal unitInterval BigOperators

namespace WP.V5.Brownian.BC
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient

/-- Strict contour-time prefixes are precisely horizontal prefixes on
all abscissas reached by the original continuous monotone contour. -/
theorem developedContourTime_lt_iff {abscissa : I → ℝ} (hA : StrictMono abscissa)
    (hCont : Continuous abscissa) {x : ℝ} (hx : x ∈ Icc (abscissa ⊥) (abscissa ⊤)) (t : I) :
    developedContourTime abscissa x < t ↔ x < abscissa t := by
  have hRange := (isPreconnected_range hCont).Icc_subset
    (mem_range_self (f := abscissa) ⊥) (mem_range_self (f := abscissa) ⊤)
  obtain ⟨s,hs⟩ := hRange hx
  rw [← hs,developedContourTime_inverse hA,hA.lt_iff_lt]

private theorem developedAbove_contour_prefix {abscissa : I → ℝ}
    (hA : StrictMono abscissa) (hCont : Continuous abscissa)
    {bottom : ℝ → ℝ} {S : Set ℝ} (hS : S ⊆ Icc (abscissa ⊥) (abscissa ⊤)) (t : I) (u : ℝ) :
    {z : ℍ | z ∈ developedAbove bottom S u ∧ developedContourTime abscissa z.re < t} =
      developedAbove bottom (S ∩ Iio (abscissa t)) u := by
  ext z
  constructor
  · rintro ⟨hz,ht⟩
    exact ⟨⟨hz.1,(developedContourTime_lt_iff hA hCont (hS hz.1) t).mp ht⟩,hz.2⟩
  · intro hz
    exact ⟨⟨hz.1.1,hz.2⟩,(developedContourTime_lt_iff hA hCont (hS hz.1.1) t).mpr hz.1.2⟩

/-- An exact raw contour time lies above one vertical line and has
zero original area inside the developed strip. -/
theorem native_normalized_developed_contour_level_area_zero (Γ : SurfaceGroup)
    (abscissa : I → ℝ) (hA : StrictMono abscissa) (hCont : Continuous abscissa)
    (bottom : ℝ → ℝ) (S : Set ℝ) (hBottom : Measurable bottom) (hMeas : MeasurableSet S)
    (hS : S ⊆ Icc (abscissa ⊥) (abscissa ⊤)) (t : I) (u : ℝ)
    (hInj : InjOn (projection Γ) (developedAbove bottom S u)) :
    ((area Γ univ)⁻¹ • area Γ) (projection Γ '' {z : ℍ |
      z ∈ developedAbove bottom S u ∧ developedContourTime abscissa z.re = t}) = 0 := by
  have hRange := (isPreconnected_range hCont).Icc_subset
    (mem_range_self (f := abscissa) ⊥) (mem_range_self (f := abscissa) ⊤)
  let line : Set ℍ := {z | z.re = abscissa t}
  have hEq : {z : ℍ | z ∈ developedAbove bottom S u ∧ developedContourTime abscissa z.re = t} =
      developedAbove bottom S u ∩ line := by
    ext z
    change (z ∈ developedAbove bottom S u ∧ developedContourTime abscissa z.re = t) ↔
      z ∈ developedAbove bottom S u ∧ z.re = abscissa t
    apply and_congr_right
    intro hz
    obtain ⟨w,hw⟩ := hRange (hS hz.1)
    rw [← hw,developedContourTime_inverse hA]
    exact hA.injective.eq_iff.symm
  have hM : MeasurableSet (developedAbove bottom S u ∩ line) :=
    (measurableSet_developedAbove hBottom hMeas u).inter
      (UpperHalfPlane.continuous_re.measurable (measurableSet_singleton (abscissa t)))
  have hZero : volume (developedAbove bottom S u ∩ line) = 0 :=
    measure_mono_null inter_subset_right (WP.Geometry.HyperbolicGaussBonnet.volume_vertical_line _)
  rw [hEq,Measure.smul_apply,smul_eq_mul,native_area_image Γ hM (hInj.mono inter_subset_left),hZero,mul_zero]

/-- On the original quotient, the full-area contour prefix has its
literal abscissa density, with the exact vertical tail on the same set. -/
theorem native_normalized_developed_contour_prefix_area (Γ : SurfaceGroup)
    (abscissa : I → ℝ) (hA : StrictMono abscissa) (hCont : Continuous abscissa)
    (bottom : ℝ → ℝ) (S : Set ℝ) (hBottom : Measurable bottom) (hMeas : MeasurableSet S)
    (hS : S ⊆ Icc (abscissa ⊥) (abscissa ⊤)) (hPos : ∀ x ∈ S, 0 < bottom x)
    (hInj : InjOn (projection Γ) (developedAbove bottom S 0)) (t : I) (u : ℝ) (hu : 0 ≤ u) :
    let μ := (area Γ univ)⁻¹ • area Γ
    μ (projection Γ '' {z : ℍ | z ∈ developedAbove bottom S u ∧ developedContourTime abscissa z.re < t}) =
      ENNReal.ofReal (Real.exp (-u)) * ((area Γ univ)⁻¹ *
        (∫⁻ x : ℝ in S ∩ Iio (abscissa t), ENNReal.ofReal (1 / bottom x))) := by
  intro μ
  rw [developedAbove_contour_prefix hA hCont hS t u]
  let window := S ∩ Iio (abscissa t)
  have hPrefix : MeasurableSet window := hMeas.inter measurableSet_Iio
  have hPos' : ∀ x ∈ window, 0 < bottom x := fun x hx => hPos x hx.1
  have hSub : developedAbove bottom window 0 ⊆ developedAbove bottom S 0 := by
    intro z hz
    exact ⟨hz.1.1,hz.2⟩
  have hInj' := hInj.mono hSub
  change μ (projection Γ '' developedAbove bottom window u) = _
  rw [native_normalized_area_developed_vertical_tail Γ bottom window u hu hBottom hPrefix hPos' hInj']
  congr 1
  rw [Measure.smul_apply,smul_eq_mul,native_area_image Γ
    (measurableSet_developedAbove hBottom hPrefix 0) hInj',volume_developedAbove bottom window 0
    hBottom hPrefix hPos']
  simp only [window,Real.exp_zero,mul_one]

/-- Within an actual red arc, the quotient's contour prefix has its
exact remaining angle and the original full-area normalizer. -/
theorem native_normalized_red_arc_contour_prefix_area (Γ : SurfaceGroup)
    (abscissa : I → ℝ) (hA : StrictMono abscissa) (hCont : Continuous abscissa)
    (c R a b q : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (haq : a ≤ q) (hqb : q ≤ b) (hb : b ≤ Real.pi)
    (hS : redArcAbscissas c R a b ⊆ Icc (abscissa ⊥) (abscissa ⊤))
    (hInj : InjOn (projection Γ) (developedAbove (redArcBottom c R) (redArcAbscissas c R a b) 0))
    (t : I) (ht : abscissa t = c + R * Real.cos q) (u : ℝ) (hu : 0 ≤ u) :
    ((area Γ univ)⁻¹ • area Γ) (projection Γ '' {z : ℍ |
      z ∈ developedAbove (redArcBottom c R) (redArcAbscissas c R a b) u ∧
        developedContourTime abscissa z.re < t}) =
      (area Γ univ)⁻¹ * (ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (b-q)) := by
  have hCut : redArcAbscissas c R a b ∩ Iio (abscissa t) = redArcAbscissas c R q b := by
    rw [ht]
    have hOrder : c + R * Real.cos q ≤ c + R * Real.cos a :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.cos_le_cos_of_nonneg_of_le_pi ha (hqb.trans hb) haq) hR.le)
    ext x
    change ((c + R * Real.cos b < x ∧ x < c + R * Real.cos a) ∧ x < c + R * Real.cos q) ↔
      c + R * Real.cos b < x ∧ x < c + R * Real.cos q
    exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,hx.2.trans_le hOrder⟩,hx.2⟩⟩
  have hArc : redArcAbscissas c R q b ⊆ redArcAbscissas c R a b := hCut ▸ inter_subset_left
  have hSub : developedAbove (redArcBottom c R) (redArcAbscissas c R q b) u ⊆
      developedAbove (redArcBottom c R) (redArcAbscissas c R a b) 0 := by
    intro z hz
    refine ⟨hArc hz.1,?_⟩
    rw [Real.exp_zero,mul_one]
    exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp hu)).trans_lt hz.2
  rw [developedAbove_contour_prefix hA hCont hS t u,hCut,Measure.smul_apply,smul_eq_mul]
  have hMeas : MeasurableSet (developedAbove (redArcBottom c R) (redArcAbscissas c R q b) u) :=
    measurableSet_developedAbove (by unfold redArcBottom; fun_prop) measurableSet_Ioo u
  rw [native_area_image Γ hMeas (hInj.mono hSub),volume_developed_redArc c R q b u hR (ha.trans haq) hqb hb]

private theorem exists_red_arc_cut_angle (c R a b x : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    ∃ q ∈ Icc a b, redArcAbscissas c R a b ∩ Iio x = redArcAbscissas c R q b := by
  let f (s : ℝ) := c + R * Real.cos s
  by_cases hLeft : x ≤ f b
  · refine ⟨b,⟨hab,le_rfl⟩,?_⟩
    ext y
    change ((f b < y ∧ y < f a) ∧ y < x) ↔ f b < y ∧ y < f b
    constructor
    · intro hy
      exact ⟨hy.1.1,hy.2.trans_le hLeft⟩
    · intro hy
      exact False.elim (lt_asymm hy.1 hy.2)
  by_cases hRight : f a ≤ x
  · refine ⟨a,⟨le_rfl,hab⟩,inter_eq_left.mpr ?_⟩
    intro y hy
    exact (show y < f a from hy.2).trans_le hRight
  have hF : Continuous f := by dsimp [f]; fun_prop
  have hConnected : IsPreconnected (f '' Icc a b) := isPreconnected_Icc.image f hF.continuousOn
  obtain ⟨q,hq,hx⟩ := hConnected.Icc_subset ⟨b,⟨hab,le_rfl⟩,rfl⟩
    ⟨a,⟨le_rfl,hab⟩,rfl⟩ ⟨(lt_of_not_ge hLeft).le,(lt_of_not_ge hRight).le⟩
  refine ⟨q,hq,?_⟩
  rw [← hx]
  have hOrder : f q ≤ f a := add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.cos_le_cos_of_nonneg_of_le_pi ha (hq.2.trans hb) hq.1) hR.le)
  ext y
  change ((f b < y ∧ y < f a) ∧ y < f q) ↔ f b < y ∧ y < f q
  exact ⟨fun hy => ⟨hy.1.1,hy.2⟩,fun hy => ⟨⟨hy.1,hy.2.trans_le hOrder⟩,hy.2⟩⟩

/-- A finite family of actual developed red strips has the exact
contour-prefix area as a sum of the clipped angular widths. This
holds also when the prefix falls between strips or on a seam. -/
theorem native_normalized_red_windows_contour_prefix_area (Γ : SurfaceGroup)
    (abscissa : I → ℝ) (hA : StrictMono abscissa) (hCont : Continuous abscissa)
    {m : ℕ} (c R a b : Fin m → ℝ) (hR : ∀ i, 0 < R i) (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ Real.pi)
    (hS : ∀ i, redArcAbscissas (c i) (R i) (a i) (b i) ⊆ Icc (abscissa ⊥) (abscissa ⊤))
    (hDis : Pairwise fun i j => Disjoint (redArcAbscissas (c i) (R i) (a i) (b i))
      (redArcAbscissas (c j) (R j) (a j) (b j)))
    (hInj : InjOn (projection Γ)
      (⋃ i, developedAbove (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (a i) (b i)) 0))
    (t : I) (u : ℝ) (hu : 0 ≤ u) :
    ∃ q : Fin m → ℝ, (∀ i, q i ∈ Icc (a i) (b i)) ∧
      (∀ i, redArcAbscissas (c i) (R i) (a i) (b i) ∩ Iio (abscissa t) =
        redArcAbscissas (c i) (R i) (q i) (b i)) ∧
      ((area Γ univ)⁻¹ • area Γ) (projection Γ '' {z : ℍ |
        (z ∈ ⋃ i, developedAbove (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (a i) (b i)) u) ∧
          developedContourTime abscissa z.re < t}) =
        (area Γ univ)⁻¹ * (ENNReal.ofReal (Real.exp (-u)) * ∑ i, ENNReal.ofReal (b i - q i)) := by
  classical
  choose q hq hCut using fun i => exists_red_arc_cut_angle (c i) (R i) (a i) (b i) (abscissa t)
    (hR i) (ha i) (hab i) (hb i)
  refine ⟨q,hq,hCut,?_⟩
  let arc (i : Fin m) := developedAbove (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (q i) (b i)) u
  have hArc (i : Fin m) : redArcAbscissas (c i) (R i) (q i) (b i) ⊆
      redArcAbscissas (c i) (R i) (a i) (b i) := hCut i ▸ inter_subset_left
  have hSub : (⋃ i, arc i) ⊆
      ⋃ i, developedAbove (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (a i) (b i)) 0 := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨i,hArc i hi.1,?_⟩
    rw [Real.exp_zero,mul_one]
    exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_exp hu)).trans_lt hi.2
  have hEach (i : Fin m) :
      {z : ℍ | z ∈ developedAbove (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (a i) (b i)) u ∧
        developedContourTime abscissa z.re < t} = arc i := by
    rw [developedAbove_contour_prefix hA hCont (hS i) t u, hCut i]
  have hEq : {z : ℍ |
      (z ∈ ⋃ i, developedAbove (redArcBottom (c i) (R i)) (redArcAbscissas (c i) (R i) (a i) (b i)) u) ∧
        developedContourTime abscissa z.re < t} = ⋃ i, arc i := by
    ext z
    constructor
    · rintro ⟨hz,ht⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i,hEach i ▸ ⟨hi,ht⟩⟩
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      obtain ⟨hArea,hTime⟩ := (hEach i).symm ▸ hi
      exact ⟨mem_iUnion.mpr ⟨i,hArea⟩,hTime⟩
  rw [hEq,Measure.smul_apply,smul_eq_mul]
  have hMeas (i : Fin m) : MeasurableSet (arc i) :=
    measurableSet_developedAbove (by unfold redArcBottom; fun_prop) measurableSet_Ioo u
  rw [native_area_image Γ (MeasurableSet.iUnion hMeas) (hInj.mono hSub)]
  congr 1
  exact volume_developed_redArc_windows c R q b u hR (fun i => (ha i).trans (hq i).1)
    (fun i => (hq i).2) hb (fun i j hne => (hDis hne).mono (hArc i) (hArc j))

end WP.V5.Brownian.BC
