import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSeparatingTwistPath
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningForwardCriterion
import Papers.WP.Proof.Geometry.ParabolicNormalizer
import Papers.WP.Proof.Geometry.AxisMatrixIntersection
import Papers.WP.Proof.Geometry.CuspOpeningAxis
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.OriginalCoreOrbitBounds
import Papers.WP.Proof.Local.CutTree.WallDeckAction
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualCoreWedge

/-! The terminal product is a primitive simple cuff whose based
holonomy is constant throughout the positive opening deformation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead

private theorem terminal_order_size (s : Shape) :
    (actualFiniteShapeTerminalOrder s).length = s.numLeaves := by
  induction s with
  | nil => rfl
  | node a l r hl hr =>
    simp only [actualFiniteShapeTerminalOrder,BinaryTree.numLeaves,List.length_append,
      List.length_map,hl,hr]

private theorem terminal_characters (s : Shape) :
    ∃ u v : FreeGroup (LeafIndex s) →* Multiplicative ℤ,
      (u (actualFiniteShapeTerminalWord s)).toAdd = 1 ∧
      (v (actualFiniteShapeTerminalWord s)).toAdd = s.numLeaves ∧
      (u (FreeGroup.of (.inl ()))).toAdd = 0 ∧
      (∀ j, (u (FreeGroup.of j)).toAdd = 0 ∨ (u (FreeGroup.of j)).toAdd = 1) ∧
      ∀ j, (v (FreeGroup.of j)).toAdd = 1 := by
  classical
  let a := actualFiniteShapeRightmostTerminal s
  let u : FreeGroup (LeafIndex s) →* Multiplicative ℤ :=
    FreeGroup.lift fun j => Multiplicative.ofAdd (if j = .inr a then 1 else 0)
  let v : FreeGroup (LeafIndex s) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have hP : u (actualFiniteShapePrefixWord s) = 1 := by
    rw [actualFiniteShapePrefixWord,map_list_prod]
    apply List.prod_eq_one
    intro x hx
    rw [List.map_map] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hia : i ≠ a := fun h =>
      actual_finite_shape_rightmost_not_in_prefix s (by rw [h] at hi; exact hi)
    simp [u,hia]
  refine ⟨u,v,?_,?_,?_,?_,?_⟩
  · rw [actual_finite_shape_terminal_word_eq_prefix,map_mul,hP,one_mul]
    simp [u,a]
  · rw [actualFiniteShapeTerminalWord,map_list_prod,List.map_map]
    simp only [Function.comp_def,v,FreeGroup.lift_apply_of,List.map_const',List.prod_replicate,
      terminal_order_size,toAdd_pow]
    simp
  · simp [u]
  · intro j
    by_cases h : j = .inr a <;> simp [u,h]
  · intro j
    simp [v]

private theorem terminal_primitive (s : Shape) :
    actualFiniteShapeTerminalWord s ≠ 1 ∧
      ∀ (w : FreeGroup (LeafIndex s)) (m : ℕ), 2 ≤ m → w ^ m ≠ actualFiniteShapeTerminalWord s := by
  obtain ⟨u,_,hu,_⟩ := terminal_characters s
  constructor
  · intro he
    simp [he] at hu
  intro w m hm he
  rw [←he,map_pow,toAdd_pow,nsmul_eq_mul] at hu
  have h : (2:ℤ) ≤ m := by exact_mod_cast hm
  by_cases hp : 1 ≤ (u w).toAdd
  · nlinarith
  · have hn : (u w).toAdd ≤ 0 := by omega
    nlinarith

private theorem terminal_not_peripheral (s : Shape) (hs : 2 ≤ s.numLeaves)
    (w b : FreeGroup (LeafIndex s)) (k : ℤ)
    (hw : (∃ j, w = FreeGroup.of j) ∨ w = (actualFiniteWPFullTerminalPeriod s)⁻¹) :
    actualFiniteShapeTerminalWord s ≠ b * w ^ k * b⁻¹ := by
  intro he
  obtain ⟨u,v,hu,hv,hr,hU,hV⟩ := terminal_characters s
  have hu' := hu
  have hv' := hv
  simp only [he,map_mul,map_zpow,map_inv,toAdd_mul,toAdd_zpow,
    toAdd_inv,zsmul_eq_mul,Int.cast_id] at hu hv
  rcases hw with ⟨j,rfl⟩ | rfl
  · rw [hV] at hv
    rcases hU j with h | h <;> rw [h] at hu <;> omega
  · simp only [actualFiniteWPFullTerminalPeriod,map_inv,map_mul,toAdd_inv,toAdd_mul,hu',hr] at hu
    have hk : k = -1 := by linarith only [hu]
    simp only [actualFiniteWPFullTerminalPeriod,map_inv,map_mul,toAdd_inv,toAdd_mul,hv',hV,hk] at hv
    linarith only [hv]

variable {s : Shape} (x : Coordinates s) (hx : StrictAdmissible 0 s x)
  [Fintype (Vertex (.inl ⟨s, x⟩))] (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)

private theorem terminal_peripheral_word (j : Fin (s.numLeaves + 2)) :
    let K := actualFiniteShapeWordEquiv x R.val
    let w := K.symm (R.val.cusps.peripheral.generator j)
    (∃ i, w = FreeGroup.of i) ∨ w = (actualFiniteWPFullTerminalPeriod s)⁻¹ := by
  intro K
  induction j using Fin.lastCases with
  | last =>
    right
    apply K.injective
    rw [K.apply_symm_apply,map_inv]
    rw [show K _ = _ from actual_finite_terminal_period_is_marked_origin_inv x hx R,inv_inv]
  | cast j =>
    let i := (actualLeafIndexEquiv ⟨s, x⟩).symm (R.val.leafLabels j)
    left
    refine ⟨i,?_⟩
    apply K.injective
    rw [K.apply_symm_apply]
    apply Subtype.ext
    rw [show K _ = _ from actual_finite_shape_word_equiv_leaf x R.val i]
    unfold i
    rw [Equiv.apply_symm_apply]
    exact R.val.leaf_generator j

/-- The ordered product opposite the opened root and origin is a genuine
primitive axial deck transformation in every strict nontrivial shape. -/
theorem opening_ordered_terminal_axis (hN : 2 ≤ s.numLeaves) :
    ∃ a : PSLAxis (openingOldReference R.val).val,
      a.deck = actualFiniteShapeWordEquiv x R.val (actualFiniteShapeTerminalWord s) ∧
      ∀ (d : ℝ) (hd : 0 ≤ d),
        (openingFoldRepresentation R.val d hd).hom a.deck = (a.deck : PSL2) := by
  let Γ := (openingOldReference R.val).val
  let K := actualFiniteShapeWordEquiv x R.val
  let b := K (actualFiniteShapeTerminalWord s)
  have hPrim : IsPrimitiveDeck Γ b := by
    refine ⟨fun h => (terminal_primitive s).1 (K.injective (h.trans K.map_one.symm)),?_⟩
    intro c m hm he
    apply (terminal_primitive s).2 (K.symm c) m hm
    apply K.injective
    rw [map_pow,K.apply_symm_apply]
    exact he
  have hAx : IsAxial (b : PSL2) := by
    by_contra hn
    have hPar := (parabolic_iff_not_axial_of_deck Γ b b.property
      (fun h => hPrim.1 (Subtype.ext h))).mpr hn
    obtain ⟨j,c,k,_,he⟩ := (R.val.cusps.peripheral.complete b).mp hPar
    apply terminal_not_peripheral s hN _ (K.symm c) k (terminal_peripheral_word x hx R j)
    apply K.injective
    rw [map_mul,map_mul,map_zpow,map_inv,K.apply_symm_apply,K.apply_symm_apply]
    exact he
  obtain ⟨a,ha,t,ht,hT⟩ := hAx
  exact ⟨⟨b,a,ha,t,ht,hT,hPrim.2⟩,rfl,opening_ordered_terminal_fixed x R.val⟩

open SideDevelopment OriginLevelDictionary
open WP.V5.RootedHolonomy.PositiveFrame (project project_neg)

/-- The normalized old width is strictly above the parabolic threshold.
The same hyperbolic matrix persists for every nonnegative opening. -/
theorem opening_ordered_terminal_width (hN : 2 ≤ s.numLeaves) :
    let Q := finiteOriginRawRootFrameSL ⟨⟨s, x⟩, hx⟩
    let t := finiteOriginScale ⟨s, x⟩ * Q 1 0 ^ 2
    let b := actualFiniteShapeWordEquiv x R.val (actualFiniteShapeTerminalWord s)
    4 < t ∧ ∀ (d : ℝ) (hd : 0 ≤ d),
      (openingFoldRepresentation R.val d hd).hom b =
        project (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹) := by
  intro Q t b
  let z := bcFiniteForestLogLambdaRatios s x
  let P := actualFiniteShapeRelativeWordSL s z (actualFiniteShapePrefixWord s)
  let C := actualFiniteShapeRelativeWordSL s z
    (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s)))
  obtain ⟨e,he⟩ := actual_finite_shape_original_terminal_relation x hx R.val
  have hWord : actualFiniteShapeRelativeWordSL s z (actualFiniteShapeTerminalWord s) = P * C := by
    rw [actual_finite_shape_terminal_word_eq_prefix]
    unfold actualFiniteShapeRelativeWordSL
    rw [map_mul]
    rfl
  have hB : (b : PSL2) = project (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹) := by
    rw [show (b : PSL2) = project (actualFiniteShapeRelativeWordSL s z
      (actualFiniteShapeTerminalWord s)) from
      (actual_finite_shape_relative_word_projects s x hx R.val _).symm,hWord]
    change P * (if e then C else -C) * leafTranslationSL = actualFiniteWPLowerUnipotent t at he
    rw [← he,mul_inv_cancel_right,map_mul,map_mul]
    cases e
    · exact congrArg (project P * ·) (project_neg C).symm
    · rfl
  obtain ⟨a,ha,_⟩ := opening_ordered_terminal_axis x hx R hN
  have hAx := WP.V5.Local.CuspLabels.axis_isAxial a
  rw [ha] at hAx
  change IsAxial (b : PSL2) at hAx
  rw [hB] at hAx
  have hTrace := (isAxial_mk_iff (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹)).mp hAx
  have hT : Matrix.trace (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹).val = 2 - t := by
    simp only [Matrix.trace_fin_two,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two]
    simp [
      Matrix.SpecialLinearGroup.SL2_inv_expl,actualFiniteWPLowerUnipotent,leafTranslationSL]
    ring
  have ht : 0 ≤ t := mul_nonneg (actual_finiteOriginScale_positive ⟨⟨s, x⟩, hx⟩).le (sq_nonneg _)
  rw [hT] at hTrace
  refine ⟨?_,fun d hd => (opening_ordered_terminal_fixed x R.val d hd).trans hB⟩
  rcases lt_abs.mp hTrace with h | h <;> linarith

end WP.V5.Brownian.BC.FiniteForestGeometry

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource
open WP.V5.Local.BasedCarrier WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead WP.V5.CuspOpening

private theorem terminal_half_orbit {t : ℝ} (ht : 0 < t) (r : ℤ → ℝ)
    (hr : ∀ m, 0 < r m ∧ r m < 1)
    (hrec : ∀ m, 1 / r (m + 1) + 1 / (1 - r m) = t) (h : r 0 ≤ 1 / 2) :
    1 ≤ t * (r 0 * (1-r 0)) := by
  let a := sInf (range r)
  have hB : BddBelow (range r) := ⟨0,by rintro _ ⟨m,rfl⟩; exact (hr m).1.le⟩
  have ha (m : ℤ) : a ≤ r m := csInf_le hB (mem_range_self m)
  have ha₁ : 0 < 1-a := sub_pos.mpr ((ha 0).trans_lt (hr 0).2)
  let c := t - 1/(1-a)
  have hle (m : ℤ) : 1 / r m ≤ c := by
    have h₀ := hrec (m-1)
    rw [sub_add_cancel] at h₀
    exact le_sub_iff_add_le.mpr (le_trans
      (add_le_add_right (one_div_le_one_div_of_le (sub_pos.mpr (hr (m-1)).2)
        (sub_le_sub_left (ha (m-1)) 1)) _) h₀.le)
  have hc : 0 < c := (one_div_pos.mpr (hr 0).1).trans_le (hle 0)
  have hinf : 1 / c ≤ a := by
    apply le_csInf (range_nonempty _)
    rintro _ ⟨m,rfl⟩
    rw [div_le_iff₀ hc,mul_comm]
    exact (div_le_iff₀ (hr m).1).mp (hle m)
  have hmul := (div_le_iff₀ hc).mp hinf
  have hprod := mul_le_mul_of_nonneg_right hmul ha₁.le
  unfold c at hprod
  rw [mul_sub a t,sub_mul,mul_assoc a (1 / (1-a)),one_div_mul_cancel ha₁.ne'] at hprod
  have hbar : 1 ≤ t * (a * (1-a)) := by linarith only [hprod]
  have hmono : a * (1-a) ≤ r 0 * (1-r 0) := by
    have hh := ha 0
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 1-a-r 0 by linarith)]
  exact hbar.trans (mul_le_mul_of_nonneg_left hmono ht.le)

private theorem terminal_full_orbit {t : ℝ} (ht : 0 < t) (r : ℤ → ℝ)
    (hr : ∀ m, 0 < r m ∧ r m < 1)
    (hrec : ∀ m, 1 / r (m + 1) + 1 / (1 - r m) = t) :
    1 ≤ t * (r 0 * (1-r 0)) := by
  rcases le_total (r 0) (1 / 2) with h | h
  · exact terminal_half_orbit ht r hr hrec h
  let p (m : ℤ) := 1-r (-m)
  have hp (m : ℤ) : 0 < p m ∧ p m < 1 :=
    ⟨sub_pos.mpr (hr (-m)).2,sub_lt_self _ (hr (-m)).1⟩
  have he (m : ℤ) : 1 / p (m + 1) + 1 / (1-p m) = t := by
    have h' := hrec (-(m + 1))
    rw [show -(m + 1)+1 = -m by omega] at h'
    unfold p
    rw [sub_sub_cancel,add_comm]
    exact h'
  have h' := terminal_half_orbit ht p hp he (by simp only [p,neg_zero]; linarith)
  simpa only [p,neg_zero,sub_sub_cancel,mul_comm (1-r 0)] using h'

/-- The projective recurrence of the actual terminal matrix forces each
non-cuspidal endpoint into the closed interval of its two fixed poles. -/
theorem opening_terminal_endpoint_barrier {t : ℝ} (ht : 0 < t) (a b : ℤ → ℝ)
    (hA : ∀ m, a (m + 1) = a m - b m)
    (hB : ∀ m, b (m + 1) = t * a m + (1 - t) * b m)
    (ha : ∀ m, a m ≠ 0) (h : ∀ m, 0 ≤ a m * (b m - a m)) :
    b 0 ^ 2 ≤ t * (a 0 * (b 0 - a 0)) := by
  have he (m : ℤ) : b m - a m ≠ 0 := by
    intro hz
    exact ha (m + 1) ((hA m).trans (sub_eq_zero.mpr (sub_eq_zero.mp hz).symm))
  have hp (m : ℤ) : 0 < a m * (b m - a m) :=
    lt_of_le_of_ne (h m) (mul_ne_zero (ha m) (he m)).symm
  have hb (m : ℤ) : b m ≠ 0 := by
    intro hz
    have hh := hp m
    rw [hz] at hh
    nlinarith only [hh,sq_nonneg (a m)]
  let r (m : ℤ) := a m / b m
  have idr (m : ℤ) : r m * (1 - r m) = a m * (b m - a m) / b m ^ 2 := by
    unfold r
    field_simp [hb m]
  have hr (m : ℤ) : 0 < r m ∧ r m < 1 := by
    have h₀ : 0 < r m * (1 - r m) := (idr m).symm ▸ div_pos (hp m) (sq_pos_of_ne_zero (hb m))
    constructor <;> nlinarith
  have hrec (m : ℤ) : 1 / r (m + 1) + 1 / (1 - r m) = t := by
    have h₁ : 1-r m = (b m-a m) / b m := by
      unfold r
      field_simp [hb m]
    rw [h₁,show r (m + 1) = a (m + 1) / b (m + 1) from rfl,one_div_div,one_div_div,hA,hB]
    rw [←neg_sub (b m) (a m),div_neg]
    field_simp [he m]
    ring
  have h₀ := terminal_full_orbit ht r hr hrec
  rw [idr,←mul_div_assoc,le_div_iff₀ (sq_pos_of_ne_zero (hb 0)),one_mul] at h₀
  exact h₀

open WP.Geometry.HyperbolicCollar

private theorem terminal_line_level (A : SL(2, ℝ)) (x : ℝ) :
    let z := A • axis x
    z.re - (z.re^2 + z.im^2) =
      (A 0 0 * (A 1 0 - A 0 0) * Real.exp x ^ 2 + A 0 1 * (A 1 1 - A 0 1)) /
        (A 1 0 ^ 2 * Real.exp x ^ 2 + A 1 1 ^ 2) := by
  intro z
  have hn : z.re^2 + z.im^2 = Complex.normSq (z : ℂ) := by
    simp [Complex.normSq_apply,pow_two]
  have hnorm : Complex.normSq (z : ℂ) =
      (A 0 0 ^ 2 * Real.exp x ^ 2 + A 0 1 ^ 2) /
        (A 1 0 ^ 2 * Real.exp x ^ 2 + A 1 1 ^ 2) := by
    unfold z
    rw [UpperHalfPlane.coe_specialLinearGroup_apply,Complex.normSq_div]
    simp [axis,Complex.normSq_apply]
    ring
  rw [hn,hnorm,show z.re = (A • axis x).re from rfl,smul_axis_re,←sub_div]
  ring

private theorem terminal_line_den (A : SL(2, ℝ)) (x : ℝ) :
    0 < A 1 0 ^ 2 * Real.exp x ^ 2 + A 1 1 ^ 2 := by
  refine lt_of_le_of_ne (by positivity) ?_
  intro h
  have hi := (A • axis x).im_pos
  rw [smul_axis_im,←h,div_zero] at hi
  exact lt_irrefl 0 hi

private theorem terminal_linear_nonneg {a b : ℝ}
    (h : ∀ x : ℝ, 0 ≤ a * Real.exp x ^ 2 + b) : 0 ≤ a ∧ 0 ≤ b := by
  have h₀ (u : ℝ) (hu : 0 < u) : 0 ≤ a * u + b := by
    simpa only [Real.exp_log (Real.sqrt_pos.mpr hu),Real.sq_sqrt hu.le]
      using h (Real.log (Real.sqrt u))
  have h₁ (c d : ℝ) (hc : ∀ u : ℝ, 0 < u → 0 ≤ c * u + d) : 0 ≤ c := by
    by_contra! hneg
    have hp : 0 < (|d|+1)/(-c) := div_pos (by positivity) (neg_pos.mpr hneg)
    have h' := hc _ hp
    have he : c * ((|d|+1)/(-c)) = -(|d|+1) := by
      field_simp [hneg.ne]
    rw [he] at h'
    linarith only [h',le_abs_self d]
  refine ⟨h₁ _ _ h₀,h₁ b a ?_⟩
  intro u hu
  have hh := mul_nonneg (h₀ u⁻¹ (inv_pos.mpr hu)) hu.le
  rwa [add_mul,mul_assoc,inv_mul_cancel₀ hu.ne',mul_one,add_comm] at hh

/-- A whole family of translates of a line inside the root half-disk is
forced behind the terminal axis. No asymptotic regularity is required. -/
theorem opening_terminal_line_barrier {t : ℝ} (ht : 0 < t) (A : ℤ → SL(2, ℝ))
    (hA : ∀ m, A (m + 1) = (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹) * A m)
    (ha : ∀ m j, A m 0 j ≠ 0)
    (h : ∀ m x, let z := A m • axis x
      z.re ^ 2 + z.im ^ 2 ≤ z.re) (x : ℝ) :
    let z := A 0 • axis x
    1 ≤ t * (z.re - (z.re ^ 2 + z.im ^ 2)) := by
  have hEndpoints (m : ℤ) := terminal_linear_nonneg
    (a := A m 0 0 * (A m 1 0 - A m 0 0)) (b := A m 0 1 * (A m 1 1 - A m 0 1)) (by
      intro y
      have hh := sub_nonneg.mpr (h m y)
      rw [terminal_line_level] at hh
      rw [le_div_iff₀ (terminal_line_den (A m) y),zero_mul] at hh
      exact hh)
  have he (j : Fin 2) : A 0 1 j ^ 2 ≤ t * (A 0 0 j * (A 0 1 j - A 0 0 j)) := by
    apply opening_terminal_endpoint_barrier ht (fun m => A m 0 j) (fun m => A m 1 j)
    · intro m
      rw [hA]
      simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
      simp [Matrix.SpecialLinearGroup.SL2_inv_expl,actualFiniteWPLowerUnipotent,leafTranslationSL]
      ring
    · intro m
      rw [hA]
      simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
      simp [Matrix.SpecialLinearGroup.SL2_inv_expl,actualFiniteWPLowerUnipotent,
        leafTranslationSL,sub_eq_add_neg,add_comm]
    · exact fun m => ha m j
    · intro m
      fin_cases j
      · exact (hEndpoints m).1
      · exact (hEndpoints m).2
  dsimp only
  rw [terminal_line_level,←mul_div_assoc,le_div_iff₀ (terminal_line_den (A 0) x),one_mul]
  linarith only [mul_le_mul_of_nonneg_right (he 0) (sq_nonneg (Real.exp x)),he 1]

open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

private theorem terminal_lift_choice {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n)
    (A : SL(2, ℝ)) (h : project A ∈ Δ.val.group) :
    ∃ a : S.lift.group, (a : SL(2, ℝ)) = A ∨ (a : SL(2, ℝ)) = -A := by
  let a := S.lift.equivalence.symm (⟨project A,h⟩ : Deck Δ)
  have he : project a = project A := by
    change (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2) = _
    rw [S.lift.projects,show S.lift.equivalence a = _ from S.lift.equivalence.apply_symm_apply _]
  exact ⟨a,sl2_eq_or_eq_neg_of_projective_eq _ _ he.symm⟩

private theorem terminal_lower_triangular_commute (t : ℝ) (A : SL(2, ℝ))
    (h : A 0 1 = 0) : Commute (actualFiniteWPLowerUnipotent t)
      (A * actualFiniteWPLowerUnipotent t * A⁻¹) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualFiniteWPLowerUnipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Fin.sum_univ_two,h]
  ring

/-- Neither endpoint of an axial deck geodesic can equal the labelled
origin at zero. This uses the genuine discrete lift. -/
theorem opening_terminal_axial_not_at_zero {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) {t : ℝ} (ht : 0 < t)
    (hP : project (actualFiniteWPLowerUnipotent t) ∈ Δ.val.group)
    (A : SL(2, ℝ)) (hA : project A ∈ Δ.val.group) (ha : IsAxial (project A)) :
    A 0 1 ≠ 0 := by
  intro h
  let _ := S.discrete
  let _ := S.free
  let P := actualFiniteWPLowerUnipotent t
  obtain ⟨a,ha'⟩ := terminal_lift_choice S A hA
  obtain ⟨b,hb'⟩ := terminal_lift_choice S P hP
  have haT : 2 < |Matrix.trace (a : SL(2, ℝ)).val| := by
    have H := (isAxial_mk_iff A).mp ha
    rcases ha' with he | he <;>
      simpa only [he,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,abs_neg] using H
  have hbT : |Matrix.trace (b : SL(2, ℝ)).val| = 2 := by
    rcases hb' with he | he <;> rw [he] <;>
      norm_num [P,actualFiniteWPLowerUnipotent,Matrix.trace_fin_two]
  have hb : b ≠ 1 := by
    intro he
    rw [he] at hb'
    rcases hb' with he | he <;>
      have hh := congrArg (fun M : SL(2, ℝ) => M 1 0) he <;>
      norm_num [P,actualFiniteWPLowerUnipotent] at hh <;> linarith
  apply WP.Geometry.HyperbolicThin.not_commute_conjugate_parabolic_hyperbolic
    S.lift.group a b haT hbT hb
  have hc := (terminal_lower_triangular_commute t A h).eq
  apply Subtype.ext
  change ((b : SL(2, ℝ)) * ((a : SL(2, ℝ)) * b * (a : SL(2, ℝ))⁻¹)) =
    ((a : SL(2, ℝ)) * b * (a : SL(2, ℝ))⁻¹) * b
  rcases ha' with he | he <;> rcases hb' with hf | hf <;>
    simp only [he,hf,P,inv_neg,mul_neg,neg_mul,neg_neg,hc]

end WP.V5.Brownian.BC.FiniteForestGeometry

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead WP.V5.CuspOpening


open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Local.CoreCover

private def terminalDenominator (d : ℝ) (z : ℍ) : ℂ := (d : ℂ) * (z : ℂ) + 1

private theorem terminalDenominator_ne_zero {d : ℝ} (hd : d ≠ 0) (z : ℍ) :
    terminalDenominator d z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [terminalDenominator,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_im,Complex.zero_im,zero_mul,add_zero,
    UpperHalfPlane.coe_im] at hi
  exact (mul_ne_zero hd z.im_ne_zero) hi

private theorem terminal_opening_im (d : ℝ) (z : ℍ) :
    (openingMatrix d • z).im = z.im / Complex.normSq (terminalDenominator d z) := by
  rw [← UpperHalfPlane.coe_im,openingMatrix_smul_coe]
  unfold openingMobius terminalDenominator
  rw [Complex.div_im]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,Complex.one_im,zero_mul,add_zero,
    Complex.add_re,Complex.mul_re,sub_zero,Complex.one_re]
  ring

private theorem terminal_opening_difference {d : ℝ} (hd : d ≠ 0) (z : ℍ) :
    (z : ℂ) - ((openingMatrix d • z : ℍ) : ℂ) =
      ((d:ℂ) * (z:ℂ)^2 - (d:ℂ) * (z:ℂ) - 1) / terminalDenominator d z := by
  rw [openingMatrix_smul_coe]
  unfold openingMobius
  change (z:ℂ) - (((1+d:ℝ):ℂ)*(z:ℂ)+1) / terminalDenominator d z = _
  field_simp [terminalDenominator_ne_zero hd z]
  unfold terminalDenominator
  push_cast
  ring

private theorem terminal_opening_square (d : ℝ) (z : ℍ) :
    Complex.normSq ((d:ℂ) * (z:ℂ)^2 - (d:ℂ) * (z:ℂ) - 1) =
      (d*(z.re^2+z.im^2-z.re)-1)^2 + (d^2+4*d)*z.im^2 := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,pow_two,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,
    Complex.one_re,Complex.one_im,zero_mul,add_zero,sub_zero]
  ring

/-- The excess of the actual displacement over its axial value is one
nonnegative square, evaluated on the original upper half-plane. -/
private theorem terminal_opening_displacement {d : ℝ} (hd : d ≠ 0) (z : ℍ) :
    Real.cosh (dist z (openingMatrix d • z)) =
      1 + (d^2+4*d)/2 + (d*(z.re^2+z.im^2-z.re)-1)^2/(2*z.im^2) := by
  rw [UpperHalfPlane.cosh_dist,dist_eq_norm,Complex.sq_norm,
    terminal_opening_difference hd z,terminal_opening_im,Complex.normSq_div,terminal_opening_square]
  field_simp [z.im_ne_zero,
    (Complex.normSq_pos.mpr (terminalDenominator_ne_zero hd z)).ne']
  ring


private theorem terminal_axis_level {d : ℝ} (hd : d < -4) (z : ℍ) :
    z ∈ axisSet (project (openingMatrix d)) ↔ d*(z.re^2+z.im^2-z.re) = 1 := by
  have hA : 2 < |Matrix.trace (openingMatrix d).val| := by
    rw [openingMatrix_trace]
    exact lt_abs.mpr (Or.inr (by linarith))
  let a := hyperbolicAxis (openingMatrix d) hA
  have h : axisSet (project (openingMatrix d)) = range a :=
    axisSet_eq_range _ a (isometry_hyperbolicAxis _ hA) _
      (translationLength_pos _ hA) (hyperbolicAxis_translates _ hA)
  rw [h]
  unfold a
  let t := translationLength (openingMatrix d)
  have ht : 0 < t := translationLength_pos (openingMatrix d) hA
  have htrace := abs_trace_eq_cosh_translationLength (openingMatrix d) hA
  rw [openingMatrix_trace,abs_of_neg (by linarith)] at htrace
  change -(2+d) = 2*Real.cosh (t/2) at htrace
  have hcosh : Real.cosh t = 1 + (d^2+4*d)/2 := by
    rw [show t = 2*(t/2) by ring,Real.cosh_two_mul]
    nlinarith only [Real.cosh_sq_sub_sinh_sq (t/2),congrArg (fun x : ℝ => x^2) htrace]
  rw [← hyperbolic_minimum_iff (openingMatrix d) hA]
  change dist z (openingMatrix d • z) = t ↔ _
  have hcoshEq : Real.cosh (dist z (openingMatrix d • z)) = Real.cosh t ↔
      dist z (openingMatrix d • z) = t := by
    constructor
    · intro h
      exact le_antisymm
        (by simpa only [abs_of_nonneg (dist_nonneg : 0 ≤ dist z (openingMatrix d • z)),
          abs_of_pos ht] using Real.cosh_le_cosh.mp h.le)
        (by simpa only [abs_of_nonneg (dist_nonneg : 0 ≤ dist z (openingMatrix d • z)),
          abs_of_pos ht] using Real.cosh_le_cosh.mp h.ge)
    · exact congrArg Real.cosh
  rw [← hcoshEq,hcosh,terminal_opening_displacement (show d ≠ 0 by linarith) z]
  have hDen : 0 < 2*z.im^2 := by positivity
  constructor
  · intro h
    have hzero : (d*(z.re^2+z.im^2-z.re)-1)^2 / (2*z.im^2) = 0 := by linarith only [h]
    have hn := (div_eq_zero_iff.mp hzero).resolve_right hDen.ne'
    have hn₀ := sq_eq_zero_iff.mp hn
    exact sub_eq_zero.mp hn₀
  · intro h'
    rw [h',sub_self]
    simp

private theorem terminal_axis_inv (g : PSL2) : axisSet g⁻¹ = axisSet g := by
  have h (z : ℍ) : dist z (g⁻¹ • z) = dist z (g • z) := by
    have h' := (isometry_smul ℍ g).dist_eq z (g⁻¹ • z)
    rw [smul_inv_smul,dist_comm] at h'
    exact h'.symm
  ext z
  simp only [axisSet,mem_ofPred_eq,h]

/-- On the terminal axis, the root half-disk inequality has precisely
the positive excess given by the reciprocal width. -/
theorem opening_terminal_axis_level {t : ℝ} (ht : 4 < t) (z : ℍ) :
    z ∈ axisSet (project (actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹)) ↔
      t * (z.re - (z.re^2 + z.im^2)) = 1 := by
  have he : actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹ = (openingMatrix (-t))⁻¹ := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [openingMatrix,actualFiniteWPLowerUnipotent,leafTranslationSL,
        Matrix.SpecialLinearGroup.SL2_inv_expl]
    ring
  rw [he,map_inv,terminal_axis_inv,terminal_axis_level (by linarith)]
  ring_nf

private theorem terminal_disk_frame (z : ℍ) :
    0 ≤ (actualFiniteWPLowerUnipotent (-1) • z).re ↔ z.re^2+z.im^2 ≤ z.re := by
  have hden : 0 < Complex.normSq (-(z:ℂ)+1) := by
    apply Complex.normSq_pos.mpr
    intro h
    have him := congrArg Complex.im h
    simp [z.im_ne_zero] at him
  have hf : ((actualFiniteWPLowerUnipotent (-1) • z : ℍ) : ℂ) = (z:ℂ)/(-(z:ℂ)+1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [actualFiniteWPLowerUnipotent]
  rw [←UpperHalfPlane.coe_re,hf,Complex.div_re,←add_div,le_div_iff₀ hden,zero_mul]
  simp only [UpperHalfPlane.coe_re,Complex.add_re,Complex.neg_re,Complex.one_re,
    UpperHalfPlane.coe_im,Complex.add_im,Complex.neg_im,Complex.one_im,add_zero,
    mul_neg,le_add_neg_iff_add_le,zero_add]
  constructor <;> intro h <;> nlinarith only [h]

/-- An orbit staying in the root half-disk forces the full axial line
there, in any chosen projective frame. -/
theorem opening_terminal_disk_of_orbit (g h : PSL2) (z : ℍ) (hg : IsAxial g)
    (hOrb : ∀ m : ℤ, let w := h • ((g^m) • z)
      w.re^2+w.im^2 ≤ w.re) {y : ℍ} (hy : y ∈ axisSet g) :
    (h • y).re^2 + (h • y).im^2 ≤ (h • y).re := by
  let G := Subgroup.zpowers g
  let B := actualFiniteWPLowerUnipotent (-1)
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective h
  let P := (B*A)⁻¹
  have hp (x : ℍ) : P⁻¹ • x = B • (A • x) := by
    rw [show P⁻¹ = B*A from inv_inv _,mul_smul]
  have hG (b : G) : -(P⁻¹ • (b • z)).re ≤ 0 * (P⁻¹ • (b • z)).im := by
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp b.property
    rw [zero_mul,neg_nonpos,hp]
    change 0 ≤ (B • (A • ((b : PSL2) • z))).re
    rw [←hm]
    exact (terminal_disk_frame _).mpr (hOrb m)
  have hc := axisSet_subset_core G g (Subgroup.mem_zpowers g) hg hy
  have hh := WP.V5.Stage1.FGCore.opposite_framed_orbit_bound_holds_on_original_core G z P
    (le_refl 0) hG hc
  rw [zero_mul,neg_nonpos,hp] at hh
  exact (terminal_disk_frame _).mp hh

end WP.V5.Brownian.BC.FiniteForestGeometry

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.ParabolicCut

namespace WP.V5.Brownian.BC.FiniteForestGeometry

private theorem terminal_wall_preserving_power (Γ : SurfaceGroup) (a : PSLAxis Γ)
    (g : Deck Γ) (h : ∀ t, (g : PSL2) • a.axis t ∈ range a.axis) :
    g ∈ Subgroup.zpowers a.deck := by
  let c : Fin 1 → PSLAxis Γ := fun _ => a
  have he : range a.axis =
      (fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range (c 0).axis := by
    simp [c]
  let L : LiftedWall Γ c := ⟨range a.axis,0,1,he⟩
  have hL : wallStabilizer Γ c L = Subgroup.zpowers a.deck := by
    simpa only [one_mul,inv_one,mul_one] using wallStabilizer_eq_primitive_zpowers Γ c L 0 1 he
  rw [← hL,mem_wallStabilizer_iff_move]
  apply Subtype.ext
  change (fun z : ℍ => (g : PSL2) • z) '' range a.axis = range a.axis
  rw [← range_comp]
  let b := (fun z : ℍ => (g : PSL2) • z) ∘ a.axis
  have hb : Isometry b := (isometry_smul ℍ (g : PSL2)).comp a.isometry
  exact WP.Geometry.HyperbolicModel.ConvexDomain.line_range_eq_of_two_points b a.axis
    hb a.isometry (hb.injective.ne zero_ne_one) (mem_range_self 0) (mem_range_self 1) (h 0) (h 1)

/-- The only possible multiple cover is excluded by the primitive
stabilizer, with no prior assumption on the projected curve. -/
theorem opening_axis_simple_of_translate_containment (Γ : SurfaceGroup) (a : PSLAxis Γ)
    (h : ∀ g : Deck Γ, g ∉ Subgroup.zpowers a.deck →
      (∃ t, (g : PSL2) • a.axis t ∈ range a.axis) →
      ∀ t, (g : PSL2) • a.axis t ∈ range a.axis) :
    InjOn (projection Γ ∘ a.axis) (Ico 0 a.period) := by
  intro x hx y hy he
  obtain ⟨g,hg⟩ := (projection_eq_iff Γ (a.axis x) (a.axis y)).mp he
  change (g : PSL2) • a.axis x = a.axis y at hg
  have hp : g ∈ Subgroup.zpowers a.deck := by
    by_contra hn
    exact hn (terminal_wall_preserving_power Γ a g (h g hn ⟨x,y,hg.symm⟩))
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hp
  rw [Subgroup.coe_zpow,psl_zpow_smul_axis _ _ _ a.translates] at hg
  have hxy := a.isometry.injective hg
  have hm : m = 0 := by
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      linarith only [mul_le_mul_of_nonneg_right h' a.period_pos.le,hxy,hx.2,hy.1]
    · exact hm
    · have h' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      linarith only [mul_le_mul_of_nonneg_right h' a.period_pos.le,hxy,hx.1,hy.2]
  simpa only [hm,Int.cast_zero,zero_mul,add_zero] using hxy

end WP.V5.Brownian.BC.FiniteForestGeometry

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.RootedHolonomy.PositiveFrame (project project_neg)

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead WP.V5.CuspOpening

private theorem terminal_level_rigidity (t : ℝ) (A : SL(2, ℝ))
    (h : ∀ x : ℝ, let z := A • axis x
      1 ≤ t * (z.re - (z.re ^ 2 + z.im ^ 2)))
    (y : ℝ) (hy : let z := A • axis y
      t * (z.re - (z.re ^ 2 + z.im ^ 2)) = 1) (x : ℝ) :
    let z := A • axis x
    t * (z.re - (z.re ^ 2 + z.im ^ 2)) = 1 := by
  let a := t * (A 0 0 * (A 1 0 - A 0 0)) - A 1 0 ^ 2
  let b := t * (A 0 1 * (A 1 1 - A 0 1)) - A 1 1 ^ 2
  have hp (u : ℝ) : 0 ≤ a * Real.exp u ^ 2 + b := by
    have hu := h u
    dsimp only at hu
    rw [terminal_line_level,←mul_div_assoc,le_div_iff₀ (terminal_line_den A u),one_mul] at hu
    unfold a b
    linarith only [hu]
  obtain ⟨ha,hb⟩ := terminal_linear_nonneg hp
  dsimp only at hy ⊢
  rw [terminal_line_level,←mul_div_assoc,div_eq_iff (terminal_line_den A y).ne',one_mul] at hy
  have he : a * Real.exp y ^ 2 + b = 0 := by
    unfold a b
    linarith only [hy]
  have hb₀ : b = 0 := by linarith only [he,hb,mul_nonneg ha (sq_nonneg (Real.exp y))]
  rw [hb₀,add_zero] at he
  have ha₀ := (mul_eq_zero.mp he).resolve_right (sq_pos_of_pos (Real.exp_pos y)).ne'
  rw [terminal_line_level,←mul_div_assoc,div_eq_iff (terminal_line_den A x).ne',one_mul]
  have h₀ := congrArg (· * Real.exp x ^ 2) ha₀
  unfold a at h₀
  unfold b at hb₀
  linarith only [h₀,hb₀]

private theorem terminal_endpoint_nonzero {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) {t : ℝ} (ht : 0 < t)
    (hP : project (actualFiniteWPLowerUnipotent t) ∈ Δ.val.group)
    (A : SL(2, ℝ)) (L : ℝ) (hA : project (A * diagonal L * A⁻¹) ∈ Δ.val.group)
    (ha : IsAxial (project (A * diagonal L * A⁻¹))) (j : Fin 2) : A 0 j ≠ 0 := by
  intro h
  apply opening_terminal_axial_not_at_zero S ht hP _ hA ha
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  have hh : A 0 0 = 0 ∨ A 0 1 = 0 := by
    fin_cases j
    · exact .inl h
    · exact .inr h
  rcases hh with hh | hh <;> simp [Matrix.SpecialLinearGroup.SL2_inv_expl,
    WP.Geometry.HyperbolicModel.Axial.diagonal,
    Matrix.SpecialLinearGroup.diag2,Matrix.SpecialLinearGroup.diag2n,hh]

set_option maxHeartbeats 1300000 in
-- All translated lines and their endpoint columns use a single fixed axial frame.
/-- The full line stays in the closed smaller half-disk whenever all
its terminal translates stay in the original root half-disk. -/
theorem opening_terminal_line_inner {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) {t : ℝ} (ht : 4 < t)
    (hP : project (actualFiniteWPLowerUnipotent t) ∈ Δ.val.group)
    (g : Deck Δ) :
    let M := actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹
    let q := project M
    q ∈ Δ.val.group → IsAxial q →
    (∀ m : ℤ, ∀ z ∈ axisSet q, let w := (q^m * (g : PSL2)) • z
      w.re^2 + w.im^2 ≤ w.re) →
    ∀ z ∈ axisSet q, let w := (g : PSL2) • z
      1 ≤ t * (w.re - (w.re^2 + w.im^2)) := by
  intro M q hq hax hDisk z hz
  have hM := (isAxial_mk_iff M).mp hax
  let B := conjugator M hM
  let L := traceLength M
  have hB : project (B * diagonal L * B⁻¹) = q := by
    change _ = project M
    rcases conjugator_spec M hM with h | h
    · exact congrArg project h.symm
    · exact (project_neg _).symm.trans (congrArg project h.symm)
  obtain ⟨G,hG⟩ := QuotientGroup.mk_surjective (g : PSL2)
  change project G = _ at hG
  let A (m : ℤ) := M^m * G * B
  have hA (m : ℤ) : A (m+1) = M * A m := by
    unfold A
    rw [zpow_add M m 1,zpow_one]
    group
  have hProj (m : ℤ) : project (M^m * G) = q^m * (g : PSL2) := by
    rw [map_mul,map_zpow,hG]
  have hEnd (m : ℤ) (j : Fin 2) : A m 0 j ≠ 0 := by
    have he : project (A m * diagonal L * (A m)⁻¹) =
        (q^m * (g : PSL2)) * q * (q^m * (g : PSL2))⁻¹ := by
      rw [show A m * diagonal L * (A m)⁻¹ =
        (M^m * G) * (B * diagonal L * B⁻¹) * (M^m * G)⁻¹ by unfold A; group]
      rw [map_mul,map_mul,map_inv,hProj,hB]
    apply terminal_endpoint_nonzero S (by linarith) hP _ L _ _ j
    · rw [he]
      exact Δ.val.group.mul_mem
        (Δ.val.group.mul_mem (Δ.val.group.mul_mem (Δ.val.group.zpow_mem hq _) g.property) hq)
        (Δ.val.group.inv_mem (Δ.val.group.mul_mem (Δ.val.group.zpow_mem hq _) g.property))
    · rw [he]
      exact WP.V5.Local.CuspLabels.isAxial_conjugate hax _
  have hRange : axisSet q = range (fun x : ℝ => B • axis x) :=
    axisSet_eq_range _ (hyperbolicAxis M hM) (isometry_hyperbolicAxis M hM) _
      (translationLength_pos M hM) (hyperbolicAxis_translates M hM)
  have he (m : ℤ) (x : ℝ) : A m • axis x =
      (q^m * (g : PSL2)) • (B • axis x) := by
    rw [← hProj]
    exact mul_smul (M^m * G) B (axis x)
  have hd (m : ℤ) (x : ℝ) : let w := A m • axis x
      w.re^2 + w.im^2 ≤ w.re := by
    rw [he]
    exact hDisk m _ (hRange.symm ▸ mem_range_self x)
  have he₀ (x : ℝ) : A 0 • axis x = (g : PSL2) • (B • axis x) := by
    rw [he,zpow_zero,one_mul]
  rw [hRange] at hz
  obtain ⟨v,rfl⟩ := hz
  rw [←he₀]
  exact opening_terminal_line_barrier (by linarith) A hA hEnd hd v

/-- If every terminal translate of a deck-translated line lies in the
original root half-disk, meeting the terminal axis forces containment. -/
theorem opening_terminal_line_containment {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) {t : ℝ} (ht : 4 < t)
    (hP : project (actualFiniteWPLowerUnipotent t) ∈ Δ.val.group)
    (g : Deck Δ) :
    let M := actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹
    let q := project M
    q ∈ Δ.val.group → IsAxial q →
    (∀ m : ℤ, ∀ z ∈ axisSet q, let w := (q^m * (g : PSL2)) • z
      w.re^2 + w.im^2 ≤ w.re) →
    (∃ z ∈ axisSet q, (g : PSL2) • z ∈ axisSet q) →
    ∀ z ∈ axisSet q, (g : PSL2) • z ∈ axisSet q := by
  intro M q hq hax hDisk hHit z hz
  have hM := (isAxial_mk_iff M).mp hax
  let B := conjugator M hM
  obtain ⟨G,hG⟩ := QuotientGroup.mk_surjective (g : PSL2)
  change project G = _ at hG
  have hRange : axisSet q = range (fun x : ℝ => B • axis x) :=
    axisSet_eq_range _ (hyperbolicAxis M hM) (isometry_hyperbolicAxis M hM) _
      (translationLength_pos M hM) (hyperbolicAxis_translates M hM)
  have he₀ (x : ℝ) : (G * B) • axis x = (g : PSL2) • (B • axis x) := by
    rw [←hG]
    exact mul_smul G B (axis x)
  have hh (x : ℝ) : let w := (G * B) • axis x
      1 ≤ t * (w.re - (w.re^2 + w.im^2)) := by
    rw [he₀]
    exact opening_terminal_line_inner S ht hP g hq hax hDisk _ (hRange.symm ▸ mem_range_self x)
  obtain ⟨w,hw,hw'⟩ := hHit
  rw [hRange] at hw hz
  obtain ⟨u,rfl⟩ := hw
  obtain ⟨v,rfl⟩ := hz
  rw [←he₀] at hw' ⊢
  exact (opening_terminal_axis_level ht _).mpr (terminal_level_rigidity t (G * B) hh u
    ((opening_terminal_axis_level ht _).mp hw') v)

end WP.V5.Brownian.BC.FiniteForestGeometry

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Brownian.BC.Geometry
open WP.V5.RootedHolonomy.PositiveFrame (project)

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead WP.V5.CuspOpening

private def terminalRetainsRoot {α : Type} [DecidableEq α] (b : α) : Subgroup (FreeGroup α) where
  carrier := {u | ∀ w : FreeGroup α, ∀ s : Bool,
    (w*u).toWord.head? = some (b,s) ↔ w.toWord.head? = some (b,s)}
  one_mem' := by intro w s; rw [mul_one]
  mul_mem' := by
    intro x y hx hy w s
    rw [←mul_assoc]
    exact (hy (w*x) s).trans (hx w s)
  inv_mem' := by
    intro x hx w s
    have h := hx (w*x⁻¹) s
    rw [inv_mul_cancel_right] at h
    exact h.symm

private theorem terminal_single_retains {α : Type} [DecidableEq α] {b i : α} (hi : i ≠ b) :
    FreeGroup.of i ∈ terminalRetainsRoot b := by
  intro w s
  change (w*FreeGroup.mk [(i,true)]).toWord.head? = some (b,s) ↔ _
  rw [FreeGroup.toWord_mul_mk_eq]
  cases w.toWord with
  | nil => simp [hi]
  | cons q l =>
    cases l with
    | nil =>
      split_ifs with h
      · have hq : q = (i,false) := by simpa using h
        simp [hq,hi]
      · simp
    | cons r l => split_ifs <;> simp

private def terminalRoot (t : FiniteTree) : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩

private theorem terminal_order_retains {s : Shape} (x : Coordinates s) :
    FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩) (actualFiniteShapeTerminalWord s) ∈
      terminalRetainsRoot (terminalRoot ⟨s, x⟩) := by
  rw [actualFiniteShapeTerminalWord,map_list_prod,List.map_map]
  apply Subgroup.list_prod_mem
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  rw [Function.comp_apply,FreeGroup.freeGroupCongr_apply,FreeGroup.map.of]
  apply terminal_single_retains
  intro h
  have he := (actualLeafIndexEquiv ⟨s, x⟩).injective
    (show actualLeafIndexEquiv ⟨s, x⟩ (.inr i) = actualLeafIndexEquiv ⟨s, x⟩ (.inl ()) from h)
  cases he

private theorem terminal_half_of_orbit (g h : PSL2) (z : ℍ) (hg : IsAxial g)
    (hOrb : (∀ m : ℤ, (h • ((g^m) • z)).re ≤ 0) ∨ ∀ m : ℤ, 1 ≤ (h • ((g^m) • z)).re)
    {y : ℍ} (hy : y ∈ axisSet g) : (h • y).re ≤ 0 ∨ 1 ≤ (h • y).re := by
  let G := Subgroup.zpowers g
  have hc := axisSet_subset_core G g (Subgroup.mem_zpowers g) hg hy
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective h
  rcases hOrb with h | h
  · have horb (b : G) : ((A⁻¹)⁻¹ • (b • z)).re ≤ 0 * ((A⁻¹)⁻¹ • (b • z)).im := by
      obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp b.property
      rw [inv_inv,zero_mul]
      change (A • ((b : PSL2) • z)).re ≤ 0
      rw [←hm]
      exact h m
    have hb := WP.V5.Stage1.FGCore.framed_orbit_bound_holds_on_original_core G z A⁻¹
      (le_refl 0) horb hc
    rw [inv_inv,zero_mul] at hb
    exact .inl hb
  · let P := (leafTranslationSL⁻¹*A)⁻¹
    have he (w : ℍ) : (P⁻¹ • w).re = (A • w).re - 1 := by
      rw [show P⁻¹ = leafTranslationSL⁻¹*A from inv_inv _,mul_smul,
        ←UpperHalfPlane.coe_re,UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [Matrix.SpecialLinearGroup.SL2_inv_expl,leafTranslationSL,sub_eq_add_neg]
    have horb (b : G) : -(P⁻¹ • (b • z)).re ≤ 0 * (P⁻¹ • (b • z)).im := by
      obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp b.property
      rw [he,zero_mul,neg_nonpos,sub_nonneg]
      change 1 ≤ (A • ((b : PSL2) • z)).re
      rw [←hm]
      exact h m
    have hb := WP.V5.Stage1.FGCore.opposite_framed_orbit_bound_holds_on_original_core G z P
      (le_refl 0) horb hc
    rw [he,zero_mul,neg_nonpos,sub_nonneg] at hb
    exact .inr hb

private def terminalBase : ℍ := ⟨⟨1/2,1⟩,by norm_num⟩

private theorem terminal_base_region : terminalBase ∈ openingFoldBaseRegion := by
  change 0 < (1/2:ℝ) ∧ (1/2:ℝ) < 1 ∧ (1/2:ℝ) < (1/2:ℝ)^2 + 1^2
  norm_num

private theorem terminal_ping_pong {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (w : FreeGroup (OpeningFoldIndex t)) (hw : w ≠ 1) :
    ∃ p : OpeningFoldIndex t × Bool, w.toWord.head? = some p ∧
      openingFoldHom D 0 w • terminalBase ∈ openingFoldExterior D 0 p.1 p.2 := by
  have hr := FreeGroup.isReduced_toWord (x := w)
  rw [openingFoldHom_toWord]
  cases h : w.toWord with
  | nil => exact (hw (by rw [←FreeGroup.mk_toWord (x := w),h]; rfl)).elim
  | cons a l =>
    rw [h] at hr
    exact ⟨a,rfl,opening_reduced_word_in_exterior D le_rfl a l hr terminal_base_region⟩

/-- A fixed power of the waist carries a based translate beyond a root wall. -/
def openingTerminalFacesRoot {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (g : Deck (openingOldReference R).val) (m : ℤ) : Prop :=
  let u := FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩) (actualFiniteShapeTerminalWord s)
  ∃ c : Bool, (u^m * (finiteOriginFoldWords R.geometry).symm g).toWord.head? =
    some (terminalRoot ⟨s, x⟩,c)

/-- Appending any nonroot word preserves the initial signed root test. -/
theorem opening_terminal_faces_nonroot {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (g : Deck (openingOldReference R).val) (m : ℤ)
    (w : FreeGroup (LeafNodeIndex s)) :
    openingTerminalFacesRoot x R (g * actualFiniteShapeWordEquiv x R (FreeGroup.map Sum.inr w)) m ↔
      openingTerminalFacesRoot x R g m := by
  let J := FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)
  let K := finiteOriginFoldWords R.geometry
  let H := terminalRetainsRoot (terminalRoot ⟨s, x⟩)
  have hw : J (FreeGroup.map Sum.inr w) ∈ H := by
    induction w using FreeGroup.induction_on with
    | one => rw [map_one,map_one]; exact H.one_mem
    | mul u v hu hv => rw [map_mul,map_mul]; exact H.mul_mem hu hv
    | inv_of i hi => rw [map_inv,map_inv]; exact H.inv_mem hi
    | of i =>
      unfold J
      rw [FreeGroup.map.of,FreeGroup.freeGroupCongr_apply,FreeGroup.map.of]
      apply terminal_single_retains
      intro h
      have he := (actualLeafIndexEquiv ⟨s, x⟩).injective
        (show actualLeafIndexEquiv ⟨s, x⟩ (.inr i) = actualLeafIndexEquiv ⟨s, x⟩ (.inl ()) from h)
      cases he
  unfold openingTerminalFacesRoot
  dsimp only
  rw [map_mul,show actualFiniteShapeWordEquiv x R (FreeGroup.map Sum.inr w) =
    K (J (FreeGroup.map Sum.inr w)) from rfl,K.symm_apply_apply,←mul_assoc]
  exact exists_congr fun c => hw _ c

/-- Either one translated terminal line is beyond the two root walls,
or every terminal translate of the line lies in the original root disk. -/
theorem opening_terminal_line_placement {s : Shape} (x : Coordinates s)
    (R : FiniteRealization ⟨s, x⟩) (g : Deck (openingOldReference R).val) :
    let b := actualFiniteShapeWordEquiv x R (actualFiniteShapeTerminalWord s)
    let q := (b : PSL2)
    IsAxial q → g ∉ Subgroup.zpowers b →
    (∀ m : ℤ, openingTerminalFacesRoot x R g m → ∀ z ∈ axisSet q, let w := (q^m * (g : PSL2)) • z
        w.re ≤ 0 ∨ 1 ≤ w.re) ∧
    ((∀ m : ℤ, ¬ openingTerminalFacesRoot x R g m) →
    ∀ m : ℤ, ∀ z ∈ axisSet q, let w := (q^m * (g : PSL2)) • z
        w.re^2 + w.im^2 ≤ w.re) := by
  intro b q hq hg
  let D := R.geometry.atlas
  let K := finiteOriginFoldWords R.geometry
  let u := FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩) (actualFiniteShapeTerminalWord s)
  let r := K.symm g
  let v (m n : ℤ) := u^m * r * u^n
  have hv (m n : ℤ) : v m n ≠ 1 := by
    intro h
    have he : b^m * g * b^n = 1 := by
      have hh := congrArg K h
      rw [map_one] at hh
      unfold v r at hh
      rw [map_mul,map_mul,map_zpow,map_zpow,K.apply_symm_apply] at hh
      exact hh
    apply hg
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨-m + -n,?_⟩
    rw [zpow_add,zpow_neg,zpow_neg]
    calc
      _ = (b^m)⁻¹ * (b^m * g * b^n) * (b^n)⁻¹ := by rw [he,mul_one]
      _ = g := by group
  have hAct (m n : ℤ) : openingFoldHom D 0 (v m n) • terminalBase =
      (q^m * (g : PSL2)) • ((q^n) • terminalBase) := by
    change (K (v m n) : PSL2) • terminalBase = _
    unfold v r
    rw [map_mul,map_mul,map_zpow,map_zpow,K.apply_symm_apply,Subgroup.coe_mul,
      Subgroup.coe_mul,Subgroup.coe_zpow,Subgroup.coe_zpow,mul_smul]
    rfl
  let a := terminalRoot ⟨s, x⟩
  have hHead (m n : ℤ) (c : Bool) : (v m n).toWord.head? = some (a,c) ↔
      (u^m*r).toWord.head? = some (a,c) :=
    (show u^n ∈ terminalRetainsRoot a from
      (terminalRetainsRoot a).zpow_mem (terminal_order_retains x) n) _ _
  constructor
  · intro m hh
    obtain ⟨c,hc⟩ := hh
    refine fun z hz => terminal_half_of_orbit q _ terminalBase hq ?_ hz
    have h (n : ℤ) : (q^m * (g : PSL2)) • ((q^n) • terminalBase) ∈
        openingFoldExterior D 0 a c := by
      obtain ⟨p,hp,he⟩ := terminal_ping_pong D (v m n) (hv m n)
      have hr : p = (a,c) := Option.some.inj (hp.symm.trans ((hHead m n c).mpr hc))
      rw [hr,hAct] at he
      exact he
    cases c
    · left
      intro n
      have hn := h n
      rw [openingFoldExterior,ite_eq_left (show a.val = rootVertex _ from rfl)] at hn
      change 0 * (_ ^ 2 + _ ^ 2) + _ < (0:ℝ) at hn
      rw [zero_mul,zero_add] at hn
      exact hn.le
    · right
      intro n
      have hn := h n
      rw [openingFoldExterior,ite_eq_left (show a.val = rootVertex _ from rfl)] at hn
      exact le_of_lt hn
  · intro hh m z hz
    refine opening_terminal_disk_of_orbit q _ terminalBase hq ?_ hz
    intro n
    obtain ⟨p,hp,he⟩ := terminal_ping_pong D (v m n) (hv m n)
    have hne : p.1.val ≠ rootVertex _ := by
      intro hr
      have hpr : p = (a,p.2) := Prod.ext (Subtype.ext hr) rfl
      exact hh m ⟨p.2,(hHead m n p.2).mp (hp.trans (congrArg some hpr))⟩
    have h := opening_other_exterior_under_old_root D 0 hne p.2 he
    rw [hAct] at h
    exact h.1.le

end WP.V5.Brownian.BC.FiniteForestGeometry

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BasedCarrier WP.V5.Local.ParabolicCut
open WP.V5.Brownian.BC.Geometry
open WP.V5.RootedHolonomy.PositiveFrame (project)

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding OpeningHead WP.V5.CuspOpening SideDevelopment

set_option maxHeartbeats 1300000 in
-- The quotient projection and the explicit holonomy have different bundled deck types.
/-- The ordered terminal product is a genuine simple waist. Its holonomy is
literally unchanged under all nonnegative openings. -/
theorem opening_simple_terminal_axis {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (hN : 2 ≤ s.numLeaves) :
    ∃ a : PSLAxis (openingOldReference R.val).val,
      a.deck = actualFiniteShapeWordEquiv x R.val (actualFiniteShapeTerminalWord s) ∧
      (∀ (d : ℝ) (hd : 0 ≤ d),
        (openingFoldRepresentation R.val d hd).hom a.deck = (a.deck : PSL2)) ∧
      InjOn (projection (openingOldReference R.val).val ∘ a.axis) (Ico 0 a.period) := by
  let Δ := (openingOldReference R.val).val
  let Q := finiteOriginRawRootFrameSL ⟨⟨s, x⟩, hx⟩
  let t := finiteOriginScale ⟨s, x⟩ * Q 1 0 ^ 2
  let M := actualFiniteWPLowerUnipotent t * leafTranslationSL⁻¹
  obtain ⟨a,ha,hOpen⟩ := opening_ordered_terminal_axis x hx R hN
  obtain ⟨ht,hWidth⟩ := opening_ordered_terminal_width x hx R hN
  change 4 < t at ht
  let q := (a.deck : PSL2)
  have he : q = project M := by
    unfold q
    rw [ha]
    exact (opening_ordered_terminal_fixed x R.val 0 le_rfl).symm.trans (hWidth 0 le_rfl)
  have hq : q ∈ Δ.val.group := a.deck.property
  have hT : project leafTranslationSL ∈ Δ.val.group := by
    let j : LeafIndex s := .inl ()
    have hh := actual_finite_shape_relative_word_projects s x hx R.val (FreeGroup.of j)
    unfold j at hh
    rw [actual_finite_shape_relative_root_sl] at hh
    rw [hh]
    exact Subtype.property _
  have hP : project (actualFiniteWPLowerUnipotent t) ∈ Δ.val.group := by
    have h := Δ.val.group.mul_mem hq hT
    rw [he,←map_mul,show M * leafTranslationSL = actualFiniteWPLowerUnipotent t from
      inv_mul_cancel_right _ _] at h
    exact h
  have hAx : IsAxial q := WP.V5.Local.CuspLabels.axis_isAxial a
  have hR : axisSet q = range a.axis :=
    axisSet_eq_range q _ a.isometry a.period a.period_pos a.translates
  refine ⟨a,ha,hOpen,opening_axis_simple_of_translate_containment Δ a ?_⟩
  intro g hg hHit r
  have hOrbit := opening_terminal_line_placement x R.val g
  rw [←ha] at hOrbit
  obtain ⟨u,v,hu⟩ := hHit
  obtain ⟨hOut,hIn⟩ := hOrbit hAx hg
  by_cases hh : ∃ m : ℤ, openingTerminalFacesRoot x R.val g m
  · obtain ⟨m,hf⟩ := hh
    have hm := hOut m hf
    have h₀ : a.axis u ∈ axisSet q := hR.symm ▸ mem_range_self u
    let w := (q^m * (g : PSL2)) • a.axis u
    have hw : w ∈ axisSet q := by
      unfold w
      rw [mul_smul,←hu,psl_zpow_smul_axis q _ _ a.translates,hR]
      exact mem_range_self _
    have hside : w.re ≤ 0 ∨ 1 ≤ w.re := hm (a.axis u) h₀
    rw [he] at hw
    have hLev := (opening_terminal_axis_level ht w).mp hw
    have hpos : 0 < w.re - (w.re^2 + w.im^2) := by
      by_contra! h
      linarith only [hLev,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t by linarith) h]
    rcases hside with h | h <;> nlinarith
  · have hm := hIn (not_exists.mp hh)
    change ∀ m : ℤ, ∀ z ∈ axisSet q, let w := (q^m * (g : PSL2)) • z
        w.re^2 + w.im^2 ≤ w.re at hm
    have hh : ∃ z ∈ axisSet q, (g : PSL2) • z ∈ axisSet q := by
      rw [hR]
      exact ⟨a.axis u,mem_range_self u,v,hu⟩
    have hr : a.axis r ∈ axisSet q := hR.symm ▸ mem_range_self r
    rw [←hR]
    rw [he] at hq hAx hm hh hr ⊢
    exact opening_terminal_line_containment R.val.cusps ht hP g hq hAx hm hh _ hr

end WP.V5.Brownian.BC.FiniteForestGeometry
