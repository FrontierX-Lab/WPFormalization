import Papers.WP.Proof.Geometry.ActualCollarInflation.Density

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CollarGeometry
open WP.V5.Spectral.CollarInflation Set

/-- Closed-endpoint derivative statements are derived on one-sided
intervals, retaining the original profile at 1 and 3. -/
lemma profile_deriv_zero {u:ℝ} (hu:u≤1):deriv profile u=0:=by
  have hd:HasDerivWithinAt profile 0 (Iic u) u:=
    (hasDerivWithinAt_const u (Iic u) (2:ℝ)).congr
      (fun v hv=>profile_eq_two v (hv.trans hu)) (profile_eq_two u hu)
  exact hd.deriv_eq_zero (uniqueDiffWithinAt_Iic u)

lemma profile_deriv_one {u:ℝ} (hu:3≤u):deriv profile u=1:=by
  have hd:HasDerivWithinAt profile 1 (Ici u) u:=
    (hasDerivAt_id u).hasDerivWithinAt.congr
      (fun v hv=>profile_eq_self v (hu.trans hv)) (profile_eq_self u hu)
  have hp:=((profile_smooth.differentiable (by simp)) u).hasDerivAt.hasDerivWithinAt (s:=Ici u)
  exact (uniqueDiffWithinAt_Ici u).eq_deriv _ hp hd

lemma profile_second_deriv_zero_left {u:ℝ} (hu:u≤1):deriv (deriv profile) u=0:=by
  have hd:HasDerivWithinAt (deriv profile) 0 (Iic u) u:=
    (hasDerivWithinAt_const u (Iic u) (0:ℝ)).congr
      (fun v hv=>profile_deriv_zero (hv.trans hu)) (profile_deriv_zero hu)
  exact hd.deriv_eq_zero (uniqueDiffWithinAt_Iic u)

lemma profile_second_deriv_zero_right {u:ℝ} (hu:3≤u):deriv (deriv profile) u=0:=by
  have hd:HasDerivWithinAt (deriv profile) 0 (Ici u) u:=
    (hasDerivWithinAt_const u (Ici u) (1:ℝ)).congr
      (fun v hv=>profile_deriv_one (hu.trans hv)) (profile_deriv_one hu)
  exact hd.deriv_eq_zero (uniqueDiffWithinAt_Ici u)

lemma profile_positive (u:ℝ):0<profile u:=lt_of_lt_of_le (by norm_num:0<(2:ℝ))
  (profile_ge_two_and_self u).1

lemma profile_deriv_smooth:ContDiff ℝ (⊤:ℕ∞) (deriv profile):=
  (contDiff_infty_iff_deriv.mp profile_smooth).2

lemma profile_second_deriv_smooth:ContDiff ℝ (⊤:ℕ∞) (deriv (deriv profile)):=
  (contDiff_infty_iff_deriv.mp profile_deriv_smooth).2

end WP.V5.Spectral.CollarGeometry
