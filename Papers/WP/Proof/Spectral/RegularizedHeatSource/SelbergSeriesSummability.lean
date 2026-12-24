import Papers.WP.Proof.Spectral.RegularizedHeatSource.OrientedHeatMellin
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.ActualCount

/-! Absolute convergence on the original oriented prefix of the Selberg
Euler product. The fixed surface supplies its own positive short period. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory Real WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.ActualOrientedPrimitive
open WP.External.HyperbolicPacking WP.V5.Stage1.OrbitalGaussian
open scoped MatrixGroups UpperHalfPlane ENNReal BigOperators

private theorem nonnegative_prod_summable {α β : Type*} {f : α→ℝ} {g : β→ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ x, 0≤f x) (hg0 : ∀ x, 0≤g x) :
    Summable (fun x : α×β => f x.1*g x.2) := by
  refine (summable_prod_of_nonneg (f:=fun x : α×β => f x.1*g x.2)
    (fun x => mul_nonneg (hf0 x.1) (hg0 x.2))).2 ⟨fun x => hg.mul_left (f x),?_⟩
  simpa only [tsum_mul_left] using hf.mul_right (∑' y,g y)

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hΓ : OrbitSurface.area Γ univ≠⊤)

include hΓ in
/-- The actual primitive catalogue has a positive systole on each fixed
finite-area surface. No uniform lower bound on a family is asserted. -/
theorem actual_unoriented_primitive_period_lower :
    ∃ d : ℝ, 0<d ∧ ∀ u : Classes.Primitive Γ, d≤Classes.length Γ u := by
  classical
  let C := ActualSurface.shortClassesOfFiniteArea Γ hΓ 1
  by_cases hC : C.Nonempty
  · obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image C (Classes.length Γ) hC
    refine ⟨min (1:ℝ) (Classes.length Γ u),lt_min one_pos (Classes.length_pos Γ u),?_⟩
    intro v
    by_cases hv : v∈C
    · exact (min_le_right _ _).trans (hmin v hv)
    · have h : 1<Classes.length Γ v := lt_of_not_ge
        (fun h => hv ((ActualSurface.mem_shortClassesOfFiniteArea Γ hΓ 1 v).mpr h))
      exact (min_le_left _ _).trans h.le
  · refine ⟨1,one_pos,?_⟩
    intro v
    exact (lt_of_not_ge (fun h => hC ⟨v,(ActualSurface.mem_shortClassesOfFiniteArea Γ hΓ 1 v).mpr h⟩)).le

include hΓ in
theorem actual_unoriented_primitive_countable : Countable (Classes.Primitive Γ) := by
  classical
  let S (j : ℕ) : Set (Classes.Primitive Γ) := ActualSurface.shortClassesOfFiniteArea Γ hΓ (j:ℝ)
  apply Set.countable_univ_iff.mp
  have hS (j : ℕ) : (S j).Countable := (ActualSurface.shortClassesOfFiniteArea Γ hΓ (j:ℝ)).finite_toSet.countable
  apply (Set.countable_iUnion hS).mono
  intro u _
  apply Set.mem_iUnion.mpr
  obtain ⟨j,hj⟩ := exists_nat_gt (Classes.length Γ u)
  exact ⟨j,(ActualSurface.mem_shortClassesOfFiniteArea Γ hΓ (j:ℝ) u).mpr hj.le⟩

include hΓ in
theorem actual_oriented_primitive_countable : Countable (Primitive Γ) := by
  let _ : Countable (Classes.Primitive Γ) := actual_unoriented_primitive_countable Γ hΓ
  exact (twoSheetEquiv Γ).symm.injective.countable

include hΓ in
private theorem actual_unoriented_period_exponential_summable (s : ℝ) (hs : 1<s) :
    Summable (fun γ : Classes.Primitive Γ => exp (-s*Classes.length Γ γ)) := by
  classical
  obtain ⟨C,hC,hCount⟩ := actual_complete_primitive_count_linear_exp
  let A := (OrbitSurface.area Γ univ).toReal
  let L := Classes.length Γ
  let j (γ : Classes.Primitive Γ) := ⌊L γ⌋₊
  let M (k : ℕ) := C*A*exp 1*exp (-(s-1)*(k:ℝ))
  have hM : Summable M := by
    have hx := Real.summable_pow_mul_exp_neg_nat_mul 0 (r:=s-1) (sub_pos.mpr hs)
    simpa only [pow_zero,one_mul,M] using hx.mul_left (C*A*exp 1)
  have hM0 (k : ℕ) : 0≤M k := by dsimp [M,A]; positivity
  apply summable_of_sum_le (fun γ => (Real.exp_pos _).le) (c:=∑'k,M k)
  intro F
  rw [←Finset.sum_fiberwise_of_maps_to (fun γ hγ => Finset.mem_image_of_mem j hγ)]
  have hBucket (k : ℕ) :
      (∑ γ ∈ F.filter (fun γ=>j γ=k), exp (-s*L γ)) ≤ M k := by
    let D := F.filter (fun γ=>j γ=k)
    have hD (γ : Classes.Primitive Γ) (hγ : γ∈D) : (k:ℝ) ≤ L γ ∧ L γ < (k:ℝ)+1 := by
      have he := (Finset.mem_filter.mp hγ).2
      rw [←he]
      exact ⟨Nat.floor_le (Classes.length_pos Γ γ).le,Nat.lt_floor_add_one _⟩
    have hSub : D ⊆ ActualSurface.shortClassesOfFiniteArea Γ hΓ ((k:ℝ)+1) := by
      intro γ hγ
      exact (ActualSurface.mem_shortClassesOfFiniteArea Γ hΓ _ γ).mpr (hD γ hγ).2.le
    calc
      _ ≤ ∑ γ ∈ D, exp (-s*(k:ℝ)) := Finset.sum_le_sum (fun γ hγ =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hD γ hγ).1 (by linarith)))
      _ = (D.card:ℝ)*exp (-s*(k:ℝ)) := by simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (C*A*exp ((k:ℝ)+1))*exp (-s*(k:ℝ)) := mul_le_mul_of_nonneg_right
        ((by exact_mod_cast Finset.card_le_card hSub : (D.card:ℝ) ≤ _) |>.trans (hCount Γ hΓ _ (by positivity)))
        (Real.exp_pos _).le
      _ = M k := by
        unfold M
        rw [mul_assoc (C*A),←Real.exp_add,mul_assoc (C*A),←Real.exp_add]
        congr 2
        ring
  exact (Finset.sum_le_sum (fun k _ => hBucket k)).trans (hM.sum_le_tsum _ (fun k _ => hM0 k))

include hΓ in
theorem actual_oriented_period_exponential_summable (s : ℝ) (hs : 1<s) :
    Summable (fun γ : Primitive Γ => exp (-s*length Γ γ)) := by
  have hU := actual_unoriented_period_exponential_summable Γ hΓ s hs
  rw [←(twoSheetEquiv Γ).summable_iff]
  have hf : Summable (fun _ : Bool => (1:ℝ)) :=
    summable_of_ne_finset_zero (s:=Finset.univ) (fun x hx => (hx (Finset.mem_univ x)).elim)
  have h := nonnegative_prod_summable hU hf (fun _=> (Real.exp_pos _).le) (fun _=>zero_le_one)
  apply h.congr
  rintro ⟨γ,j⟩
  simp only [Function.comp_apply,length_twoSheetEquiv,mul_one]

/-- Positive logarithmic Euler coefficient of one actual primitive and one
positive repetition. There is no factor for forgetting orientation. -/
def orientedSelbergLogTerm (s : ℝ) (p : Primitive Γ × ℕ) : ℝ :=
  let u := ((p.2:ℝ)+1)*length Γ p.1
  exp (-s*u)/(((p.2:ℝ)+1)*(1-exp (-u)))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem orientedSelbergLogTerm_nonneg (s : ℝ) (p : Primitive Γ × ℕ) :
    0 ≤ orientedSelbergLogTerm Γ s p := by
  let u := ((p.2:ℝ)+1)*length Γ p.1
  have hu : 0<u := by dsimp [u]; positivity [length_pos Γ p.1]
  have h := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  change 0≤exp (-s*u)/(((p.2:ℝ)+1)*(1-exp (-u)))
  positivity

include hΓ in
/-- The entire actual oriented logarithmic repetition series is summable
on the original real convergent half-line s>1. -/
theorem actual_oriented_selberg_log_summable (s : ℝ) (hs : 1<s) :
    Summable (orientedSelbergLogTerm Γ s) := by
  obtain ⟨d,hd,hD⟩ := actual_unoriented_primitive_period_lower Γ hΓ
  let D := (1-exp (-d))⁻¹
  have hDen : 0<1-exp (-d) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  have hD0 : 0<D := inv_pos.mpr hDen
  have hρ : ‖exp (-s*d)‖<1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  let F (γ : Primitive Γ) := D*exp (-s*length Γ γ)
  let R (m : ℕ) := (exp (-s*d))^m
  have hF : Summable F := (actual_oriented_period_exponential_summable Γ hΓ s hs).mul_left D
  have hR : Summable R := summable_geometric_of_norm_lt_one hρ
  have hF0 (γ : Primitive Γ) : 0≤F γ := mul_nonneg hD0.le (Real.exp_pos _).le
  have hR0 (m : ℕ) : 0≤R m := pow_nonneg (Real.exp_pos _).le _
  have h := nonnegative_prod_summable hF hR hF0 hR0
  apply h.of_nonneg_of_le (orientedSelbergLogTerm_nonneg Γ s)
  rintro ⟨γ,m⟩
  let L := length Γ γ
  let u := ((m:ℝ)+1)*L
  have hℓ : d≤L := hD (forget Γ γ)
  have hu : L+(m:ℝ)*d≤u := by dsimp [u]; nlinarith [mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg m)]
  have hdU : d≤u := hℓ.trans ((le_add_of_nonneg_right (by positivity)).trans hu)
  have hU0 : 0<u := hd.trans_le hdU
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hu (by linarith : -s≤0))
  have hh : 1-exp (-d) ≤ ((m:ℝ)+1)*(1-exp (-u)) := by
    have he : exp (-u)≤exp (-d) := Real.exp_le_exp.mpr (neg_le_neg hdU)
    have hpos : 0≤1-exp (-u) := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hU0))).le
    exact (sub_le_sub_left he _).trans (le_mul_of_one_le_left hpos (by linarith [Nat.cast_nonneg (α:=ℝ) m]))
  change exp (-s*u)/(((m:ℝ)+1)*(1-exp (-u))) ≤ F γ*R m
  calc
    _ ≤ exp (-s*u)/(1-exp (-d)) := div_le_div_of_nonneg_left (Real.exp_pos _).le hDen hh
    _ ≤ exp (-s*(L+(m:ℝ)*d))/(1-exp (-d)) := div_le_div_of_nonneg_right hExp hDen.le
    _ = _ := by
      unfold F R D
      rw [←Real.exp_nat_mul,show -s*(L+(m:ℝ)*d)=-s*L+(m:ℝ)*(-s*d) by ring,Real.exp_add]
      ring

end WP.V5.Stage1.RegularizedHeat
