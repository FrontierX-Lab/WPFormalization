import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceDecay

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set

lemma nativeLaplace_uniform_cone_decay {u : ℂ} (hu : ‖u‖=1) (him : u.im≠0)
    {c : ℝ} (hc : 0<c) :
    ∃ C R : ℝ, 0<C ∧ 0<R ∧ ∀ t : ℝ, R≤t → ∀ x : ℂ, c*t≤(x*u).re →
      x∈nativeLaplaceDomain u ∧ ‖nativeLaplace u x‖≤C*Real.rpow t (-4) := by
  let b := rayVolterraWeight (2/|u.im|)
  have hb : 0<b := by dsimp [b, rayVolterraWeight]; positivity
  let C := 96*rayCubicConstant u/c^4
  let R := 2*b/c+1
  have hC : 0<C := by dsimp [C]; exact div_pos (mul_pos (by norm_num) (rayCubicConstant_pos him)) (pow_pos hc _)
  have hR : 0<R := by dsimp [R]; positivity
  refine ⟨C,R,hC,hR,?_⟩
  intro t ht x hx
  have ht0 : 0<t := hR.trans_le ht
  have hprod : 2*b+c≤t*c := by
    have hh := mul_le_mul_of_nonneg_right ht hc.le
    dsimp [R] at hh
    rw [add_mul, div_mul_cancel₀ _ hc.ne', one_mul] at hh
    exact hh
  have hδ : 0<(x*u).re-b := by nlinarith
  have hdom : x∈nativeLaplaceDomain u := sub_pos.mp hδ
  refine ⟨hdom, (nativeLaplace_fourth_order_bound hu him hdom).trans ?_⟩
  have hhalf : t*c/2≤(x*u).re-b := by nlinarith
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ)≤t*c/2) hhalf 4
  have hnum : 0≤6*rayCubicConstant u := mul_nonneg (by norm_num) (rayCubicConstant_pos him).le
  have hsmall : 0<(t*c/2)^4 := by positivity
  apply (div_le_div_of_nonneg_left hnum hsmall hp).trans_eq
  dsimp [C]
  rw [show (-4:ℝ)=-(4:ℝ) by norm_num, Real.rpow_neg ht0.le, show (4:ℝ)=(4:ℕ) by norm_num,
    Real.rpow_natCast]
  field_simp
  ring

end WP.Analysis.PainleveBorel
