import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualRootDelaunay
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginLeafHorocycleHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldGroup
import Papers.WP.Proof.Geometry.AxisMatrixIntersection

/-! The normalized lower-right coefficient of a genuine old lift
is bounded using the entire physical root Voronoi ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening
open Common OriginLevelDictionary
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

private theorem nonneg_of_large_square {a b v : ℝ}
    (h : ∀ y : ℝ, v ≤ y → 0 ≤ a*y^2+b) : 0 ≤ a := by
  by_contra! ha
  let m := max (v^2) ((b+1)/(-a))
  have hm : 0 ≤ m := le_trans (sq_nonneg v) (le_max_left _ _)
  have hs : v ≤ Real.sqrt m := by
    have hsq : v^2 ≤ Real.sqrt m ^ 2 := (Real.sq_sqrt hm).symm ▸ le_max_left _ _
    nlinarith [Real.sqrt_nonneg m]
  have he := h _ hs
  rw [Real.sq_sqrt hm] at he
  have hb : (b+1)/(-a) ≤ m := le_max_right _ _
  have hl := (div_le_iff₀ (neg_pos.mpr ha)).mp hb
  nlinarith only [hl,he]

private theorem originQuotient_formula (A : SL(2, ℝ)) (z : ℍ) (D : ℝ) :
    let w := A⁻¹ • z
    (w.re^2+w.im^2)/(D*w.im) =
      ((A 1 1*z.re-A 0 1)^2+(A 1 1*z.im)^2)/(D*z.im) := by
  intro w
  have h := folded_mobius_height (oldOpeningOriginFrame * A⁻¹) z
  rw [mul_smul,(root_origin_turn_form _).2.1] at h
  have h₁ : (oldOpeningOriginFrame * A⁻¹) 1 0 = A 1 1 := by
    simp [oldOpeningOriginFrame, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  have h₂ : (oldOpeningOriginFrame * A⁻¹) 1 1 = -A 0 1 := by
    simp [oldOpeningOriginFrame, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  rw [h₁,h₂,←sub_eq_add_neg] at h
  rw [mul_comm D,mul_comm D z.im,←div_div,←div_div]
  exact congrArg (fun r : ℝ => r/D) (by simpa only [inv_div] using congrArg Inv.inv h)

set_option maxHeartbeats 1200000 in
-- No assumption about a choice of marking is needed for the old lift.
/-- Every old projective lift has lower-right entry of absolute value
at least one, for a strict finite tree with at least two ordinary leaves. -/
theorem opening_old_origin_lower_bound (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (A : SL(2, ℝ)) (hA : (QuotientGroup.mk A : PSL2) ∈ holonomyGroup R.geometry.atlas) :
    1 ≤ (A 1 1)^2 := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let g : Deck Γ := ⟨QuotientGroup.mk A,hA⟩
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let a : PSL2 := QuotientGroup.mk (R.cusps.atlas.scaling (R.cusps.labels i))
  let D := Real.sqrt 2 / finiteOriginScale t.val
  have hD : 0 < D := div_pos (Real.sqrt_pos.mpr (by norm_num)) (actual_finiteOriginScale_positive t)
  obtain ⟨b,hb⟩ := old_opening_left_origin_level_mem_deck_orbit t R
  obtain ⟨v,_,hv⟩ := actual_old_opening_root_voronoi_stem_eq_ray t R hN
  apply sub_nonneg.mp
  apply nonneg_of_large_square (b:=(A 1 1*v.re-A 0 1)^2-v.re^2) (v:=v.im)
  intro y hy
  let z : ℍ := ⟨⟨v.re,y⟩,v.im_pos.trans_le hy⟩
  have hz : z ∈ oldOpeningRootVoronoiStem t R :=
    hv.symm ▸ (show z.re = v.re ∧ v.im ≤ z.im from ⟨rfl,hy⟩)
  have h := hz.2 (g*b)
  change (z.re^2+z.im^2)/(D*z.im) ≤ 1 / ((a⁻¹*((g*b:Deck Γ):PSL2)⁻¹) • z).im at h
  rw [Subgroup.coe_mul,mul_inv_rev,←mul_assoc,mul_smul,←hb] at h
  have hsm : (g:PSL2)⁻¹ • z = A⁻¹ • z := by
    change (QuotientGroup.mk A : PSL2)⁻¹ • z = _
    rw [←QuotientGroup.mk_inv,mk_smul]
  rw [hsm,originQuotient_formula] at h
  have hq := (div_le_div_iff_of_pos_right (mul_pos hD z.im_pos)).mp h
  change v.re^2+y^2 ≤ (A 1 1*v.re-A 0 1)^2+(A 1 1*y)^2 at hq
  nlinarith only [hq]

private def sideCoeff (s : Bool) (a b : ℝ) : ℝ := if s then b^2-a*b else a*b

private theorem sideCoeff_continuous (s : Bool) (a b : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => sideCoeff s (a x) (b x) := by
  cases s <;> simp only [sideCoeff,Bool.false_eq_true,↓reduceIte] <;> fun_prop

private theorem nonneg_square_coeff {a b : ℝ}
    (h : ∀ y : ℝ, 0 < y → 0 ≤ a*y^2+b) : 0 ≤ a ∧ 0 ≤ b := by
  refine ⟨nonneg_of_large_square (v:=1) (fun y hy => h y (zero_lt_one.trans_le hy)),?_⟩
  have hu : Ioi (0:ℝ) ⊆ {y | 0 ≤ a*y^2+b} := fun y hy => h y hy
  have hc : IsClosed {y : ℝ | 0 ≤ a*y^2+b} := isClosed_le continuous_const (by fun_prop)
  have hn : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by simp
  simpa using (closure_minimal hu hc hn)

private theorem opening_columns (A : SL(2, ℝ)) (s : Bool)
    (h : ∀ z ∈ openingFoldBaseRegion, if s then (A • z).re ≤ 1 else 0 ≤ (A • z).re) :
    0 ≤ sideCoeff s (A 0 0) (A 1 0) ∧ 0 ≤ sideCoeff s (A 0 1) (A 1 1) := by
  apply nonneg_square_coeff
  intro y hy
  let a (x : ℝ) := A 0 0*x+A 0 1
  let b (x : ℝ) := A 1 0*x+A 1 1
  let p := sideCoeff s (A 0 0) (A 1 0)
  let U := {x : ℝ | 0 ≤ p*y^2+sideCoeff s (a x) (b x)}
  have hc : IsClosed U := isClosed_le continuous_const
    (continuous_const.add (sideCoeff_continuous s a b
      (by unfold a; fun_prop) (by unfold b; fun_prop)))
  have hsub : Ioo (0:ℝ) (min 1 (y^2)) ⊆ U := by
    rintro x ⟨hx,hx'⟩
    let z : ℍ := ⟨⟨x,y⟩,hy⟩
    have hm : z ∈ openingFoldBaseRegion :=
      ⟨hx,(lt_min_iff.mp hx').1,
       (lt_min_iff.mp hx').2.trans_le (le_add_of_nonneg_left (sq_nonneg _))⟩
    have hz := h z hm
    have he : (A • z).re = (a x*b x + A 0 0*y*(A 1 0*y))/(b x^2+(A 1 0*y)^2) := by
      change (↑(A • z) : ℂ).re = _
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [z,Complex.div_re,Complex.normSq_apply,a,b,pow_two,←add_div]
    have hd : 0 < b x^2 + (A 1 0*y)^2 := by
      have hi := (A • z).im_pos
      rw [folded_mobius_height] at hi
      apply lt_of_le_of_ne (by positivity)
      intro he
      change 0 < y/(b x^2 + (A 1 0*y)^2) at hi
      rw [←he,div_zero] at hi
      exact lt_irrefl 0 hi
    rw [he] at hz
    change 0 ≤ p*y^2+sideCoeff s (a x) (b x)
    unfold p
    cases s with
    | true =>
      simp only [sideCoeff,↓reduceIte,div_le_iff₀ hd] at hz ⊢
      nlinarith only [hz]
    | false =>
      simp only [sideCoeff,Bool.false_eq_true,↓reduceIte,le_div_iff₀ hd] at hz ⊢
      nlinarith only [hz]
  have h₀ : (0:ℝ) ∈ closure (Ioo (0:ℝ) (min 1 (y^2))) := by
    have ht : (0:ℝ) < min 1 (y^2) := lt_min one_pos (sq_pos_of_pos hy)
    rw [closure_Ioo ht.ne]
    exact ⟨le_rfl,ht.le⟩
  simpa [U,p,a,b] using (closure_minimal hsub hc h₀)

private def rootLetter (d : ℝ) (s : Bool) : SL(2, ℝ) :=
  if s then openingMatrix d else (openingMatrix d)⁻¹

private theorem opening_growth_step {d : ℝ} (hd : 0 ≤ d) (A B : SL(2, ℝ)) (s : Bool)
    (ha : 0 ≤ sideCoeff s (A⁻¹ 0 0) (A⁻¹ 1 0))
    (hb : 0 ≤ sideCoeff (!s) (B 0 1) (B 1 1)) :
    ((A * rootLetter 0 s * B) 1 1)^2 ≤ ((A * rootLetter d s * B) 1 1)^2 := by
  have hsq (u v : ℝ) (h : 0 ≤ u*v) : u^2 ≤ (u+d*v)^2 := by
    nlinarith only [mul_nonneg hd h,sq_nonneg (d*v)]
  cases s with
  | true =>
    have ha' : 0 ≤ (A 1 0)^2 + A 1 1*A 1 0 := by
      simpa [sideCoeff,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two] using ha
    have hb' : 0 ≤ B 0 1 * B 1 1 := hb
    have h₁ := mul_nonneg ha' (sq_nonneg (B 0 1))
    have h₂ := mul_nonneg hb' (sq_nonneg (A 1 0+A 1 1))
    have h := hsq (A 1 0*B 0 1 + (A 1 0+A 1 1)*B 1 1)
      ((A 1 0+A 1 1)*B 0 1) (by nlinarith only [h₁,h₂])
    convert h using 1 <;>
      simp only [rootLetter,↓reduceIte,openingMatrix,Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
        Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring
  | false =>
    have ha' : A 1 1 * A 1 0 ≤ 0 := by
      simpa [sideCoeff,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two] using ha
    have hb' : 0 ≤ (B 1 1)^2 - B 0 1 * B 1 1 := hb
    have h₁ := mul_nonpos_of_nonpos_of_nonneg ha' (sq_nonneg (B 1 1-B 0 1))
    have h₂ := mul_nonneg hb' (sq_nonneg (A 1 1))
    have h := hsq (A 1 0*(B 0 1-B 1 1) + A 1 1*B 1 1)
      (A 1 1*(B 1 1-B 0 1)) (by nlinarith only [h₁,h₂])
    convert h using 1 <;>
      simp only [rootLetter,Bool.false_eq_true,↓reduceIte,openingMatrix,
        Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
        Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> ring

variable {t : FiniteTree} (D : DevelopingAtlas (.inl t))
private def avoidsNext (A : SL(2, ℝ)) (l : List (OpeningFoldIndex t × Bool)) : Prop :=
  ∀ p k, l = p::k → ∀ z ∈ openingFoldBaseRegion,
    A⁻¹ • z ∉ openingFoldExterior D 0 p.1 p.2

private theorem avoidsNext_cons (A C : SL(2, ℝ)) (p : OpeningFoldIndex t × Bool)
    (l : List (OpeningFoldIndex t × Bool)) (hl : FreeGroup.IsReduced (p::l))
    (ha : avoidsNext D A (p::l)) (hc : (QuotientGroup.mk C : PSL2) = openingFoldLetter D 0 p) :
    avoidsNext D (A*C) l := by
  rintro q k rfl z hz
  have hrel := (FreeGroup.isReduced_cons_cons.mp hl).1
  have hn : (p.1,!p.2) ≠ q := by
    intro hq
    subst q
    have h : p.2 = !p.2 := hrel rfl
    cases he : p.2 <;> simp [he] at h
  let U := (fun w : ℍ => (QuotientGroup.mk A⁻¹ : PSL2) • w) '' openingFoldBaseRegion
  have hu : IsOpen U :=
    (Homeomorph.smul (QuotientGroup.mk A⁻¹ : PSL2)).isOpenMap _ isOpen_openingFoldBaseRegion
  have hdis : Disjoint U (openingFoldExterior D 0 p.1 (!(!p.2))) := by
    rw [Bool.not_not]
    apply disjoint_left.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact ha p _ rfl w hw
  have hw := opening_fold_letter_moves_open_set D 0 p.1 (!p.2) hu
    (show (QuotientGroup.mk A⁻¹ : PSL2) • z ∈ U from ⟨z,hz,rfl⟩) hdis
  rw [opening_fold_letter_opposite_inverse,←hc,←QuotientGroup.mk_inv,
    ←mul_smul,←QuotientGroup.mk_mul,←mul_inv_rev,mk_smul] at hw
  exact disjoint_left.mp (pairwise_openingFoldExterior D le_rfl hn) hw

private theorem root_side_test (A : SL(2, ℝ)) (v : OpeningFoldIndex t)
    (hv : v.val = rootVertex _) (s : Bool)
    (h : ∀ z ∈ openingFoldBaseRegion, A • z ∉ openingFoldExterior D 0 v s) :
    0 ≤ sideCoeff s (A 0 0) (A 1 0) ∧ 0 ≤ sideCoeff s (A 0 1) (A 1 1) := by
  apply opening_columns
  intro z hz
  have hh := h z hz
  rw [openingFoldExterior,ite_eq_left hv] at hh
  cases s with
  | true => exact not_lt.mp hh
  | false =>
    have hw : ¬ ((0:ℝ)*((A • z).re^2+(A • z).im^2)+(A • z).re < 0) := hh
    simpa using hw

private theorem nonroot_opening_left_or_right {d : ℝ} (hd : 0 ≤ d)
    (v : OpeningFoldIndex t) (hv : v.val = rootVertex _) (s : Bool)
    (q : OpeningFoldIndex t × Bool) (hn : q ≠ (v, s))
    {z : ℍ} (hz : z ∈ openingFoldExterior D d q.1 q.2) :
    z ∉ openingFoldExterior D 0 v s := by
  by_cases h : q.1.val = rootVertex _
  · have hq : q.1 = v := Subtype.ext (h.trans hv.symm)
    have hr : q.2 ≠ s := fun he => hn (Prod.ext hq he)
    rw [openingFoldExterior,ite_eq_left h] at hz
    rw [openingFoldExterior,ite_eq_left hv]
    cases e₁ : q.2 <;> cases s <;> try exact (hr e₁).elim
    · rw [e₁] at hz
      have hneg : d*(z.re^2+z.im^2)+z.re < 0 := hz
      change ¬ 1 < z.re
      nlinarith [mul_nonneg hd (show 0 ≤ z.re^2+z.im^2 by positivity)]
    · rw [e₁] at hz
      have hpos : 1 < z.re := hz
      change ¬ (0:ℝ)*(z.re^2+z.im^2)+z.re < 0
      linarith
  · have he : openingFoldExterior D d q.1 q.2 = openingFoldExterior D 0 q.1 q.2 := by
      simp only [openingFoldExterior,ite_eq_right h]
    rw [he] at hz
    exact disjoint_left.mp (pairwise_openingFoldExterior D le_rfl hn) hz

private theorem opening_suffix_test {d : ℝ} (hd : 0 ≤ d)
    (v : OpeningFoldIndex t) (hv : v.val = rootVertex _) (s : Bool)
    (l : List (OpeningFoldIndex t × Bool)) (hl : FreeGroup.IsReduced ((v, s)::l))
    (B : SL(2, ℝ)) (hb : (QuotientGroup.mk B : PSL2) = openingFoldWord D d l) :
    0 ≤ sideCoeff (!s) (B 0 1) (B 1 1) := by
  refine (root_side_test D B v hv (!s) ?_).2
  intro z hz
  rw [←mk_smul,hb]
  cases l with
  | nil =>
    rw [openingFoldWord,List.map_nil,List.prod_nil,one_smul]
    exact disjoint_left.mp (opening_fold_base_disjoint_exterior D le_rfl v (!s)) hz
  | cons q l =>
    obtain ⟨hrel,hq⟩ := FreeGroup.isReduced_cons_cons.mp hl
    have hn : q ≠ (v, !s) := by
      intro hx
      subst q
      have h : s = !s := hrel rfl
      cases s <;> contradiction
    exact nonroot_opening_left_or_right D hd v hv (!s) q hn
      (opening_reduced_word_in_exterior D hd q l hq hz)

private theorem old_letter_mem (p : OpeningFoldIndex t × Bool) :
    openingFoldLetter D 0 p ∈ holonomyGroup D := by
  rw [←openingFoldGroup_zero_eq_old_holonomy]
  refine ⟨FreeGroup.mk [p],?_⟩
  rcases p with ⟨v,s⟩
  cases s <;> simp [openingFoldHom,FreeGroup.lift_mk,openingFoldLetter]

private theorem opening_lift_lower_aux {d : ℝ} (hd : 0 ≤ d)
    (hOld : ∀ A : SL(2, ℝ), (QuotientGroup.mk A : PSL2) ∈ holonomyGroup D → 1 ≤ (A 1 1)^2)
    (l : List (OpeningFoldIndex t × Bool)) (hl : FreeGroup.IsReduced l)
    (A : SL(2, ℝ)) (hm : (QuotientGroup.mk A : PSL2) ∈ holonomyGroup D)
    (ha : avoidsNext D A l) :
    ∃ B : SL(2, ℝ), (QuotientGroup.mk B : PSL2) = openingFoldWord D d l ∧
      1 ≤ ((A*B) 1 1)^2 := by
  induction l generalizing A with
  | nil => exact ⟨1,by simp [openingFoldWord],by rw [mul_one]; exact hOld A hm⟩
  | cons p l ih =>
    have ht : FreeGroup.IsReduced l := by
      cases l with
      | nil => exact FreeGroup.IsReduced.nil
      | cons q l => exact (FreeGroup.isReduced_cons_cons.mp hl).2
    have hInd (C : SL(2, ℝ)) (hc : (QuotientGroup.mk C : PSL2) = openingFoldLetter D 0 p) :
        ∃ B : SL(2, ℝ), (QuotientGroup.mk B : PSL2) = openingFoldWord D d l ∧
          1 ≤ ((A*C*B) 1 1)^2 :=
      ih ht (A*C) (by
        rw [QuotientGroup.mk_mul,hc]
        exact (holonomyGroup D).mul_mem hm (old_letter_mem D p))
        (avoidsNext_cons D A C p l hl ha hc)
    rcases p with ⟨v,s⟩
    by_cases hv : v.val = rootVertex _
    · have hc (x : ℝ) : (QuotientGroup.mk (rootLetter x s) : PSL2) =
          openingFoldLetter D x (v, s) := by
        cases s <;> simp [rootLetter,openingFoldLetter,openingFoldGenerator,hv]
      obtain ⟨B,hb,hh⟩ := hInd _ (hc 0)
      refine ⟨rootLetter d s * B,?_,?_⟩
      · rw [QuotientGroup.mk_mul,hc,hb]
        rfl
      · rw [←mul_assoc]
        exact hh.trans (opening_growth_step hd A B s
          (root_side_test D A⁻¹ v hv s (ha _ _ rfl)).1
          (opening_suffix_test D hd v hv s l hl B hb))
    · obtain ⟨C,hc⟩ := QuotientGroup.mk_surjective (openingFoldLetter D 0 (v, s))
      obtain ⟨B,hb,hh⟩ := hInd C hc
      refine ⟨C * B,?_,by rw [←mul_assoc]; exact hh⟩
      have he : openingFoldLetter D 0 (v, s) = openingFoldLetter D d (v, s) := by
        simp [openingFoldLetter,openingFoldGenerator,hv]
      rw [QuotientGroup.mk_mul,hc,he,hb]
      rfl

/-- Replacing the root letter increases the squared denominator
of each origin lift. In particular every positive opening retains
the unit lower bound of the original Voronoi ray. -/
theorem opening_origin_lift_lower_bound (x : StrictFiniteTree 0)
    (R : FiniteRealization x.val) (hN : 2 ≤ x.val.1.numLeaves) {d : ℝ} (hd : 0 ≤ d)
    (A : SL(2, ℝ)) (hA : (QuotientGroup.mk A : PSL2) ∈ (openingFoldHom R.geometry.atlas d).range) :
    1 ≤ (A 1 1)^2 := by
  let E := R.geometry.atlas
  obtain ⟨w,hw⟩ := hA
  have hm : (QuotientGroup.mk (1:SL(2, ℝ)) : PSL2) ∈ holonomyGroup E := by simp
  have ha : avoidsNext E 1 w.toWord := by
    intro p k _ z hz
    rw [inv_one,one_smul]
    exact disjoint_left.mp (opening_fold_base_disjoint_exterior E le_rfl _ _) hz
  obtain ⟨B,hB,h⟩ := opening_lift_lower_aux E hd (opening_old_origin_lower_bound x R hN)
    w.toWord FreeGroup.isReduced_toWord 1 hm ha
  rw [one_mul] at h
  rw [openingFoldHom_toWord] at hw
  rcases sl2_eq_or_eq_neg_of_projective_eq B A (hB.trans hw) with rfl | rfl
  · exact h
  · simpa only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_sq] using h

private theorem origin_strip_normal_form {d : ℝ} (hd : 0 ≤ d)
    (hB : ∀ A : SL(2, ℝ), (QuotientGroup.mk A : PSL2) ∈ (openingFoldHom D d).range → 1 ≤ (A 1 1)^2)
    (l : List (OpeningFoldIndex t × Bool)) (hl : FreeGroup.IsReduced l) :
    ∃ (c : PSL2) (A : SL(2, ℝ)), c ∈ (openingFoldHom D d).range ∧
      Commute c (QuotientGroup.mk (openingMatrix d) : PSL2) ∧
      openingFoldWord D d l = c * QuotientGroup.mk A ∧
      0 ≤ A 0 1 * (A 1 1 - A 0 1) := by
  induction l with
  | nil =>
    refine ⟨1,1,Subgroup.one_mem _,Commute.one_left _,?_,?_⟩
    · simp [openingFoldWord]
    · simp
  | cons p l ih =>
    by_cases hp : p.1.val = rootVertex _
    · have ht : FreeGroup.IsReduced l := by
        cases l with
        | nil => exact FreeGroup.IsReduced.nil
        | cons q l => exact (FreeGroup.isReduced_cons_cons.mp hl).2
      obtain ⟨c,A,hc,he,hw,ha⟩ := ih ht
      let a := openingFoldLetter D d p
      have hm : a ∈ (openingFoldHom D d).range := by
        refine ⟨FreeGroup.mk [p],?_⟩
        unfold a
        rcases p with ⟨v,s⟩
        cases s <;> simp [openingFoldHom,FreeGroup.lift_mk,openingFoldLetter]
      have hu : Commute a (QuotientGroup.mk (openingMatrix d) : PSL2) := by
        simp only [a,openingFoldLetter,openingFoldGenerator,ite_eq_left hp]
        split_ifs
        · exact Commute.refl _
        · exact (Commute.refl _).inv_left
      refine ⟨a*c,A,(openingFoldHom D d).range.mul_mem hm hc,hu.mul_left he,?_,ha⟩
      change a * openingFoldWord D d l = _
      rw [hw,mul_assoc]
    · obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (openingFoldWord D d (p::l))
      refine ⟨1,A,Subgroup.one_mem _,Commute.one_left _,by rw [one_mul,hA],?_⟩
      let v : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩
      have h (s : Bool) : 0 ≤ sideCoeff s (A 0 1) (A 1 1) := by
        refine (root_side_test D A v rfl s ?_).2
        intro z hz
        rw [←mk_smul,hA]
        exact nonroot_opening_left_or_right D hd v rfl s p
          (fun he => hp (congrArg (fun x => x.1.val) he))
          (opening_reduced_word_in_exterior D hd p l hl hz)
      have h₀ : 0 ≤ A 0 1 * A 1 1 := h false
      have h₁ : 0 ≤ (A 1 1)^2 - A 0 1 * A 1 1 := h true
      have hmem : (QuotientGroup.mk A : PSL2) ∈ (openingFoldHom D d).range := by
        refine ⟨FreeGroup.mk (p::l),?_⟩
        rw [openingFoldHom_toWord,FreeGroup.toWord_mk,hl.reduce_eq,hA]
      have he : 0 < (A 1 1)^2 := zero_lt_one.trans_le (hB A hmem)
      apply le_of_mul_le_mul_left _ he
      nlinarith only [mul_nonneg h₀ h₁]

/-- Every origin lift has a representative between the two normalized
root sides after translation by a commuting element of the physical group. -/
theorem opening_origin_strip (x : StrictFiniteTree 0)
    (R : FiniteRealization x.val) (hN : 2 ≤ x.val.1.numLeaves) {d : ℝ} (hd : 0 ≤ d)
    {g : PSL2} (hg : g ∈ (openingFoldHom R.geometry.atlas d).range) :
    ∃ (c : PSL2) (A : SL(2, ℝ)), c ∈ (openingFoldHom R.geometry.atlas d).range ∧
      Commute c (QuotientGroup.mk (openingMatrix d) : PSL2) ∧
      g = c * QuotientGroup.mk A ∧ 1 ≤ (A 1 1)^2 ∧ 0 ≤ A 0 1 * (A 1 1 - A 0 1) := by
  have hB := opening_origin_lift_lower_bound x R hN hd
  obtain ⟨w,rfl⟩ := hg
  obtain ⟨c,A,hc,he,hw,ha⟩ := origin_strip_normal_form R.geometry.atlas hd hB
    w.toWord FreeGroup.isReduced_toWord
  rw [←openingFoldHom_toWord] at hw
  refine ⟨c,A,hc,he,hw,hB A ?_,ha⟩
  rw [←inv_mul_eq_iff_eq_mul.mpr hw]
  exact (openingFoldHom R.geometry.atlas d).range.mul_mem
    ((openingFoldHom R.geometry.atlas d).range.inv_mem hc) ⟨_,rfl⟩

end WP.V5.Brownian.BC.OpeningHead
