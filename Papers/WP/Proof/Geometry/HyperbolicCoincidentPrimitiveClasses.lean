import Papers.WP.Proof.Geometry.HyperbolicAxisOrientation

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification Axial.PrimitiveRoots
open WP.Geometry.HyperbolicBoundary

/-- A primitive element which is an integer power of another group element
is that element or its inverse; the zero power is excluded by primitivity. -/
theorem eq_or_inv_of_primitive_zpow {G : Type*} [Group G] (g h : G)
    (hp : ∀ a : G, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ h) (n : ℤ) (he : h = g ^ n) :
    h = g ∨ h = g⁻¹ := by
  cases n with
  | ofNat m =>
    have he : h = g ^ m := he.trans (zpow_natCast g m)
    by_cases hm0 : m = 0
    · have hh : h = 1 := by simpa only [hm0, pow_zero] using he
      exact False.elim (hp 1 2 (by norm_num) (by simpa only [one_pow] using hh.symm))
    by_cases hm1 : m = 1
    · exact Or.inl (by simpa only [hm1, pow_one] using he)
    exact False.elim (hp g m (by omega) he.symm)
  | negSucc m =>
    by_cases hm0 : m = 0
    · exact Or.inr (by simpa only [hm0, zpow_negSucc, zero_add, pow_one] using he)
    have he' : (g⁻¹) ^ (m + 1) = h := by
      simpa only [zpow_negSucc, inv_pow] using he.symm
    exact False.elim (hp g⁻¹ (m + 1) (by omega) he')

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Coincident actual axes of primitive deck elements give the same actual
unoriented conjugacy class. The inter-axis frame may reverse orientation;
no erroneous deck trace bound is imposed on that frame. -/
theorem conjugateOrInverse_of_coincident_axes (γ δ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)
    (hpγ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ)
    (hpδ : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ)
    (b : Γ)
    (hdiam : ∀ t : unitInterval,
      (axisCurve ((conjugator γ hγ)⁻¹ * b * conjugator δ hδ) t).im = 0) :
    ∃ c : Γ, δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹ := by
  let P := conjugator γ hγ
  let R := conjugator δ hδ
  let Q : SL(2, ℝ) := P⁻¹ * b * R
  let η : Γ := b * δ * b⁻¹
  have hηtrans (t : ℝ) : (η : SL(2, ℝ)) • ((b : SL(2, ℝ)) • hyperbolicAxis δ hδ t) =
      (b : SL(2, ℝ)) • hyperbolicAxis δ hδ (t + translationLength (δ : SL(2, ℝ))) := by
    change ((b : SL(2, ℝ)) * δ * (b : SL(2, ℝ))⁻¹) • _ = _
    rw [mul_smul, mul_smul, inv_smul_smul, hyperbolicAxis_translates]
  obtain ⟨r, hr | hr⟩ := exists_shift_or_reverse_of_diameter Q hdiam
  · have hcurve (t : ℝ) : (b : SL(2, ℝ)) • hyperbolicAxis δ hδ t =
        hyperbolicAxis γ hγ (t + r) := by
      change (b : SL(2, ℝ)) • (R • axis t) = P • axis (t + r)
      calc
        _ = P • (Q • axis t) := by simp only [Q, mul_smul, smul_inv_smul]
        _ = _ := congrArg (fun z : ℍ => P • z) (hr t)
    have hshift (t : ℝ) : (η : SL(2, ℝ)) • hyperbolicAxis γ hγ t =
        hyperbolicAxis γ hγ (t + translationLength (δ : SL(2, ℝ))) := by
      calc
        _ = (η : SL(2, ℝ)) • ((b : SL(2, ℝ)) • hyperbolicAxis δ hδ (t - r)) := by
          rw [hcurve, sub_add_cancel]
        _ = _ := hηtrans (t - r)
        _ = _ := by rw [hcurve]; congr 1; ring
    have hc := commute_of_axis_shifts Γ (hyperbolicAxis γ hγ) η γ
      (translationLength (δ : SL(2, ℝ))) (translationLength (γ : SL(2, ℝ)))
      hshift (hyperbolicAxis_translates γ hγ)
    obtain ⟨n, hn⟩ := (commute_iff_zpow_of_primitive_root Γ γ γ hγ hpγ 1 (by norm_num)
      (by simp) η).mp hc
    have hpη : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ η := by
      intro a m hm he
      apply hpδ (b⁻¹ * a * b) m hm
      calc
        _ = b⁻¹ * a ^ m * b := by simpa only [inv_inv] using (conj_pow (i := m) (a := b⁻¹) (b := a))
        _ = δ := by rw [he]; dsimp [η]; group
    rcases eq_or_inv_of_primitive_zpow γ η hpη n hn with he | he
    · refine ⟨b⁻¹, Or.inl ?_⟩
      have h : b * δ * b⁻¹ = γ := he
      rw [← h]; group
    · refine ⟨b⁻¹, Or.inr ?_⟩
      have h : b * δ * b⁻¹ = γ⁻¹ := he
      rw [← h]; group
  · have hcurve (t : ℝ) : (b : SL(2, ℝ)) • hyperbolicAxis δ hδ t =
        hyperbolicAxis γ hγ (-t + r) := by
      change (b : SL(2, ℝ)) • (R • axis t) = P • axis (-t + r)
      calc
        _ = P • (Q • axis t) := by simp only [Q, mul_smul, smul_inv_smul]
        _ = _ := congrArg (fun z : ℍ => P • z) (hr t)
    have hshift (t : ℝ) : (η : SL(2, ℝ)) • hyperbolicAxis γ hγ t =
        hyperbolicAxis γ hγ (t + -translationLength (δ : SL(2, ℝ))) := by
      calc
        _ = (η : SL(2, ℝ)) • ((b : SL(2, ℝ)) • hyperbolicAxis δ hδ (r - t)) := by
          rw [hcurve]; congr 2; ring
        _ = _ := hηtrans (r - t)
        _ = _ := by rw [hcurve]; congr 1; ring
    have hc := commute_of_axis_shifts Γ (hyperbolicAxis γ hγ) η γ
      (-translationLength (δ : SL(2, ℝ))) (translationLength (γ : SL(2, ℝ)))
      hshift (hyperbolicAxis_translates γ hγ)
    obtain ⟨n, hn⟩ := (commute_iff_zpow_of_primitive_root Γ γ γ hγ hpγ 1 (by norm_num)
      (by simp) η).mp hc
    have hpη : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ η := by
      intro a m hm he
      apply hpδ (b⁻¹ * a * b) m hm
      calc
        _ = b⁻¹ * a ^ m * b := by simpa only [inv_inv] using (conj_pow (i := m) (a := b⁻¹) (b := a))
        _ = δ := by rw [he]; dsimp [η]; group
    rcases eq_or_inv_of_primitive_zpow γ η hpη n hn with he | he
    · refine ⟨b⁻¹, Or.inl ?_⟩
      have h : b * δ * b⁻¹ = γ := he
      rw [← h]; group
    · refine ⟨b⁻¹, Or.inr ?_⟩
      have h : b * δ * b⁻¹ = γ⁻¹ := he
      rw [← h]; group

end WP.Geometry.HyperbolicModel.FreeLoops
