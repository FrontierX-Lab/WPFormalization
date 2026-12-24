import Papers.WP.Proof.Local.TightPowerDescent

/-! Every segment of a shortest lift is minimizing relative to the filling kernel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {Λ Δ : SurfaceGroup} (M : Cover Λ Δ)

theorem step_pow {a : PSL2} {f : ℝ → ℍ} {T : ℝ}
    (h : ∀ t, a • f t = f (t + T)) (k : ℕ) (s : ℝ) : a ^ k • f s = f (s + k * T) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, ih, h, Nat.cast_succ]
    congr 1
    ring

theorem axial_pow (a : Deck Δ) (ha : IsAxial (a : PSL2)) (k : ℕ) (hk : 0 < k) :
    IsAxial ((a ^ k : Deck Δ) : PSL2) := by
  obtain ⟨f,hf,T,hT,h⟩ := ha
  rw [Subgroup.coe_pow]
  exact ⟨f,hf,k*T,by positivity,step_pow h k⟩

theorem minimize (hfin : ShortSpectrum Λ) (hax : Axes M)
    (a : PSLAxis Λ) (hn : M.deck a.deck ≠ 1) (ha : IsAxial (M.deck a.deck : PSL2))
    (hmin : ∀ u, M.deck u = M.deck a.deck → a.period ≤ physicalLength (u : PSL2))
    (s t : ℝ) (u : Deck Λ) (hu : M.deck u = 1) :
    |s - t| ≤ dist (a.axis s) ((u : PSL2) • a.axis t) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|s-t| / a.period)
  have hb := (div_lt_iff₀ a.period_pos).mp hk
  have h (x y : ℝ) (v : Deck Λ) (hv : M.deck v = 1) (hxy : x ≤ y)
      (hd : y - x ≤ k * a.period) :
      y - x ≤ dist (a.axis x) ((v : PSL2) • a.axis y) := by
    have hs := power_bound M hfin hax _ hn (axial_pow _ ha) _ a.period_pos hmin
      k (v * a.deck ^ k) (by rw [map_mul, hv, one_mul, map_pow])
    have hj := hs.trans (length_le_move _ (a.axis x))
    rw [Subgroup.coe_mul, Subgroup.coe_pow, mul_smul, step_pow a.translates] at hj
    have ht := dist_triangle (a.axis x) ((v : PSL2) • a.axis y)
      ((v : PSL2) • a.axis (x + k * a.period))
    rw [(isometry_smul ℍ (v : PSL2)).dist_eq, a.isometry.dist_eq, Real.dist_eq,
      abs_of_nonpos (by linarith)] at ht
    linarith
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h s t u hu hst (by linarith [neg_le_abs (s-t)])
  rw [abs_of_nonneg (sub_nonneg.mpr hts)]
  have he := h t s u⁻¹ (by rw [map_inv, hu, inv_one]) hts (by linarith [le_abs_self (s-t)])
  rw [Subgroup.coe_inv, ← (isometry_smul ℍ (u : PSL2)).dist_eq (a.axis t), smul_inv_smul,
    dist_comm] at he
  exact he

end WP.V5.GenuineChildCut.TightFill
