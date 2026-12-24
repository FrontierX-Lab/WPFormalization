import Papers.WP.Proof.Spectral.Hecke.Poincare.DigitOrbit
import Papers.WP.Proof.Spectral.Hecke.Poincare.PoincareSeriesComparison

/-! Enumeration of the actual effective Hecke action with optional endpoint
inversions. Both of those inversions fix the original basepoint. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeIndexTwoProof

private def endpoint {G : Type*} [Group G] (S : G) (b : Bool) : G :=
  if b then S else 1

private theorem endpoint_flip {G : Type*} [Group G] (S : G) (hS : S*S=1) (b : Bool) :
    S * endpoint S b = endpoint S (!b) := by
  cases b <;> simp [endpoint,hS]

private def digitProduct {G : Type*} [Group G] (A S : G) (ds : List HeckeDigit) : G :=
  (ds.map (fun d => A^d.value * S)).prod

private def normalExpression {G : Type*} [Group G] (A S : G)
    (l : Bool) (ds : List HeckeDigit) (r : Bool) : G :=
  endpoint S l * digitProduct A S ds * endpoint S r

private theorem pow_mul_normalExpression {G : Type*} [Group G] (A S : G)
    (hS : S*S=1) (k : ℤ) (hk : k ≠ 0) (l : Bool) (ds : List HeckeDigit) (r : Bool) :
    ∃ l' ds' r', A^k * normalExpression A S l ds r = normalExpression A S l' ds' r' := by
  obtain ⟨e,he⟩ := exists_heckeDigit_value hk
  cases l
  · cases ds with
    | nil =>
      refine ⟨false,[e],!r,?_⟩
      simp only [normalExpression,endpoint,digitProduct,Bool.false_eq_true,ite_false,List.map_nil,
        List.prod_nil,one_mul,List.map_cons,List.prod_cons,mul_one,he,mul_assoc]
      change A^k * endpoint S r = A^k * (S * endpoint S (!r))
      rw [endpoint_flip S hS (!r),Bool.not_not]
    | cons d ds =>
      have heq :
          A^k * normalExpression A S false (d::ds) r =
            A^(k+d.value) * normalExpression A S true ds r := by
        simp only [normalExpression,endpoint,digitProduct,Bool.false_eq_true,ite_false,ite_true,
          List.map_cons,List.prod_cons,one_mul,zpow_add,mul_assoc]
      by_cases h : k+d.value = 0
      · refine ⟨true,ds,r,?_⟩
        rw [heq,h,zpow_zero,one_mul]
      · obtain ⟨e',he'⟩ := exists_heckeDigit_value h
        refine ⟨false,e'::ds,r,?_⟩
        rw [heq]
        simp only [normalExpression,endpoint,digitProduct,ite_true,Bool.false_eq_true,ite_false,
          List.map_cons,List.prod_cons,one_mul,mul_assoc,he']
  · refine ⟨false,e::ds,r,?_⟩
    simp only [normalExpression,endpoint,digitProduct,ite_true,Bool.false_eq_true,ite_false,
      List.map_cons,List.prod_cons,one_mul,mul_assoc,he]

private theorem normalExpression_of_mem_closure {G : Type*} [Group G] (A S : G) (hS : S*S=1)
    {x : G} (hx : x ∈ Subgroup.closure {A,S}) :
    ∃ l ds r, x = normalExpression A S l ds r := by
  induction hx using Subgroup.closure_induction_left with
  | one =>
    exact ⟨false,[],false,by simp [normalExpression,endpoint,digitProduct]⟩
  | mul_left x hx y _ ih =>
    obtain ⟨l,ds,r,rfl⟩ := ih
    rcases hx with hx|hx
    · subst x
      simpa using pow_mul_normalExpression A S hS 1 (by decide) l ds r
    · subst x
      exact ⟨!l,ds,r,by simp only [normalExpression,←mul_assoc,endpoint_flip S hS]⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨l,ds,r,rfl⟩ := ih
    rcases hx with hx|hx
    · subst x
      simpa using pow_mul_normalExpression A S hS (-1) (by decide) l ds r
    · subst x
      rw [inv_eq_of_mul_eq_one_right hS]
      exact ⟨!l,ds,r,by simp only [normalExpression,←mul_assoc,endpoint_flip S hS]⟩

abbrev heckePermutation := MulAction.toPermHom (SL(2,ℝ)) ℍ

private theorem actualDigit_mem (w : ℝ) (d : HeckeDigit) : actualDigit w d ∈ heckeSLGroup w := by
  exact (heckeSLGroup w).mul_mem
    ((heckeSLGroup w).zpow_mem (Subgroup.subset_closure (Or.inl rfl)) d.value)
    (Subgroup.subset_closure (Or.inr rfl))

private theorem actualDigitWord_mem (w : ℝ) (ds : List HeckeDigit) :
    actualDigitWord w ds ∈ heckeSLGroup w := by
  induction ds with
  | nil => exact (heckeSLGroup w).one_mem
  | cons d ds ih => exact (heckeSLGroup w).mul_mem (actualDigit_mem w d) ih

def actualDigitElement (w : ℝ) (ds : List HeckeDigit) : heckeGroup w :=
  ⟨heckePermutation (actualDigitWord w ds),⟨_,actualDigitWord_mem w ds,rfl⟩⟩

private def actualInversion (w : ℝ) : heckeGroup w :=
  ⟨heckePermutation heckeInversion,⟨_,Subgroup.subset_closure (Or.inr rfl),rfl⟩⟩

private theorem digitProduct_eq (w : ℝ) (ds : List HeckeDigit) :
    digitProduct (heckePermutation (parabolicA w)) (heckePermutation heckeInversion) ds =
      heckePermutation (actualDigitWord w ds) := by
  induction ds with
  | nil =>
    change 1 = heckePermutation (1 : SL(2,ℝ))
    exact (map_one _).symm
  | cons d ds ih =>
    unfold digitProduct at ih ⊢
    rw [ List.map_cons,List.prod_cons,ih,actualDigitWord_cons,actualDigit,map_mul,map_mul,map_zpow]

private def enumeration (w : ℝ) (p : Bool × (Bool × List HeckeDigit)) : heckeGroup w :=
  endpoint (actualInversion w) p.1 * actualDigitElement w p.2.2 * endpoint (actualInversion w) p.2.1

private theorem enumeration_surjective (w : ℝ) : Function.Surjective (enumeration w) := by
  intro x
  have hx : x.val ∈ Subgroup.closure {heckePermutation (parabolicA w),heckePermutation heckeInversion} := by
    simpa only [← heckeGroup_closure_actions] using x.property
  obtain ⟨l,ds,r,he⟩ := normalExpression_of_mem_closure _ _ inversion_action_square hx
  refine ⟨(l,r,ds),Subtype.ext ?_⟩
  simp only [enumeration,normalExpression,digitProduct_eq] at he ⊢
  rw [he]
  cases l <;> cases r <;> rfl

private theorem enumeration_distance (w : ℝ) (p : Bool × (Bool × List HeckeDigit)) :
    dist UpperHalfPlane.I ((enumeration w p).val UpperHalfPlane.I) =
      dist UpperHalfPlane.I (actualDigitWord w p.2.2 • UpperHalfPlane.I) := by
  obtain ⟨l,r,ds⟩ := p
  have hIso (z : ℍ) : dist UpperHalfPlane.I (heckeInversion • z) = dist UpperHalfPlane.I z := by
    calc
      _ = dist (heckeInversion • UpperHalfPlane.I) (heckeInversion • z) := by rw [inversion_fixes_I]
      _ = _ := (isometry_smul ℍ heckeInversion).dist_eq _ _
  cases l <;> cases r
  · rfl
  · change dist UpperHalfPlane.I (actualDigitWord w ds • (heckeInversion • UpperHalfPlane.I)) = _
    rw [inversion_fixes_I]
  · exact hIso _
  · change dist UpperHalfPlane.I (heckeInversion • (actualDigitWord w ds • (heckeInversion • UpperHalfPlane.I))) = _
    rw [inversion_fixes_I,hIso]

theorem hecke_digit_summable_iff {w : ℝ} (hw : 2 ≤ w) (s : ℝ) :
    PoincareConverges w s ↔
      Summable (fun ds : List HeckeDigit => Real.exp
        (-s * dist UpperHalfPlane.I (actualDigitWord w ds • UpperHalfPlane.I))) := by
  let u (ds : List HeckeDigit) := Real.exp
    (-s * dist UpperHalfPlane.I (actualDigitWord w ds • UpperHalfPlane.I))
  let v (x : heckeGroup w) := Real.exp (-s * dist UpperHalfPlane.I (x.val UpperHalfPlane.I))
  change Summable v ↔ Summable u
  constructor
  · intro h
    have hi : Function.Injective (actualDigitElement w) := by
      intro ds es he
      have hh := congrArg (fun x : heckeGroup w => x.val UpperHalfPlane.I) he
      exact actualDigitWord_orbit_injective hw hh
    have hc : Summable (fun ds : List HeckeDigit => v (actualDigitElement w ds)) := h.comp_injective hi
    have heq (ds : List HeckeDigit) : v (actualDigitElement w ds) = u ds := rfl
    exact hc.congr heq
  · intro h
    have hu (ds : List HeckeDigit) : 0 ≤ u ds := (Real.exp_pos _).le
    have h₀ : Summable (fun p : Bool × List HeckeDigit => u p.2) :=
      (summable_bool_product u hu).2 h
    have hb : Summable (fun p : Bool × (Bool × List HeckeDigit) => u p.2.2) :=
      (summable_bool_product (fun p : Bool × List HeckeDigit => u p.2) (fun p => hu p.2)).2 h₀
    have he : ∀ p, v (enumeration w p) = u p.2.2 := by
      intro p
      change Real.exp (-s * dist UpperHalfPlane.I ((enumeration w p).val UpperHalfPlane.I)) = _
      rw [enumeration_distance]
    let f (x : heckeGroup w) := Classical.choose (enumeration_surjective w x)
    have hf (x : heckeGroup w) : enumeration w (f x) = x :=
      Classical.choose_spec (enumeration_surjective w x)
    have hf' : Function.Injective f := fun x y hxy =>
      (hf x).symm.trans ((congrArg (enumeration w) hxy).trans (hf y))
    have hEq (x : heckeGroup w) : u (f x).2.2 = v x :=
      (he (f x)).symm.trans (congrArg v (hf x))
    have hc : Summable (fun x : heckeGroup w => u (f x).2.2) := hb.comp_injective hf'
    exact hc.congr hEq

#print axioms hecke_digit_summable_iff

end WP.V5.Spectral.HeckePoincareProof
