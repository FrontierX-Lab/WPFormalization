import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.HoroballClipping
import Papers.WP.Proof.Geometry.UnitCuspGeometry

/-! Full preimages of distinct standard cusp regions are disjoint.
Within one primitive class, overlapping deck translates describe the
same lifted open horoball. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification

theorem framedOpenHoroball_eq_height_image (P : SL(2, ℝ)) (t : ℝ) :
    framedOpenHoroball P t = (fun z : ℍ => P • z) '' {z | Real.exp t < z.im} := by
  ext z
  constructor
  · intro hz
    exact ⟨P⁻¹ • z, (Real.lt_log_iff_exp_lt (P⁻¹ • z).im_pos).mp hz, smul_inv_smul P z⟩
  · rintro ⟨w, hw, rfl⟩
    change t < Real.log (P⁻¹ • (P • w)).im
    rw [inv_smul_smul, Real.lt_log_iff_exp_lt w.im_pos]
    exact hw

theorem smul_image_framedOpenHoroball (g P : SL(2, ℝ)) (t : ℝ) :
    (fun z : ℍ => g • z) '' framedOpenHoroball P t = framedOpenHoroball (g * P) t := by
  rw [framedOpenHoroball_eq_height_image, framedOpenHoroball_eq_height_image, image_image]
  simp only [mul_smul]

private theorem exists_standard_period_lift (P A : SL(2, ℝ)) (t : ℝ)
    (h : inFrame P A = unipotent 1 ∨ inFrame P A = -unipotent 1)
    (z : ℍ) (hz : Real.exp t < z.im) :
    ∃ w ∈ horoballStrip 1 (Real.exp t), ∃ n : ℤ, A ^ n • (P • z) = P • w := by
  obtain ⟨n, hn⟩ := exists_integer_horizontal_reduce 1 z.re (by norm_num)
  refine ⟨(n : ℝ) +ᵥ z, ⟨?_, by rwa [UpperHalfPlane.vadd_im]⟩, n, ?_⟩
  · simpa only [UpperHalfPlane.vadd_re, add_comm, abs_one, mul_one] using hn
  · rw [framed_parabolic_zpow P A 1 h n z, mul_one]

/-- One physical cusp region is projected by its actual positive-height
half-open period. -/
theorem image_framedOpenHoroball_eq_period (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (t : ℝ)
    (γ : Γ) (h : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    OrbitSurface.projection Γ '' framedOpenHoroball P t =
      OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 (Real.exp t)) := by
  rw [framedOpenHoroball_eq_height_image]
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨w, hw, n, he⟩ := exists_standard_period_lift P γ t h z hz
    refine ⟨P • w, ⟨w, hw, rfl⟩, ?_⟩
    rw [← he]
    exact OrbitSurface.projection_smul Γ (γ ^ n) (P • z)
  · exact image_mono (image_mono fun _ hz => hz.2)

theorem preimage_projection_image_framedOpenHoroball (Γ : Subgroup SL(2, ℝ))
    (P : SL(2, ℝ)) (t : ℝ) :
    OrbitSurface.projection Γ ⁻¹' (OrbitSurface.projection Γ '' framedOpenHoroball P t) =
      ⋃ g : Γ, framedOpenHoroball ((g : SL(2, ℝ)) * P) t := by
  ext z
  simp only [mem_preimage, mem_image, mem_iUnion]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp he
    exact ⟨g, smul_image_framedOpenHoroball _ _ _ ▸ ⟨w, hw, hg⟩⟩
  · rintro ⟨g, hg⟩
    rw [← smul_image_framedOpenHoroball] at hg
    obtain ⟨w, hw, rfl⟩ := hg
    exact ⟨w, hw, (OrbitSurface.projection_smul Γ g w).symm⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Two deck lifts of the same original embedded cusp region either agree
as sets or are disjoint, at every standard truncation depth. -/
theorem same_standard_cusp_lifts_eq_or_disjoint
    (P : SL(2, ℝ)) (γ : primitiveParabolics Γ) (t : ℝ) (ht : 0 ≤ t)
    (h : inFrame P γ.val = unipotent 1 ∨ inFrame P γ.val = -unipotent 1)
    (g k : Γ) :
    framedOpenHoroball ((g : SL(2, ℝ)) * P) t = framedOpenHoroball ((k : SL(2, ℝ)) * P) t ∨
      Disjoint (framedOpenHoroball ((g : SL(2, ℝ)) * P) t)
        (framedOpenHoroball ((k : SL(2, ℝ)) * P) t) := by
  by_cases hDis : Disjoint (framedOpenHoroball ((g : SL(2, ℝ)) * P) t)
      (framedOpenHoroball ((k : SL(2, ℝ)) * P) t)
  · exact Or.inr hDis
  · left
    obtain ⟨z, hzG, hzK⟩ := Set.not_disjoint_iff.mp hDis
    rw [framedOpenHoroball_eq_height_image] at hzG hzK
    obtain ⟨x, hx, hg⟩ := hzG
    obtain ⟨y, hy, hk⟩ := hzK
    have hz : (g : SL(2, ℝ)) • (P • x) = (k : SL(2, ℝ)) • (P • y) := by
      rw [← mul_smul, ← mul_smul]
      exact hg.trans hk.symm
    obtain ⟨u, hu, n, hn⟩ := exists_standard_period_lift P γ.val t h x hx
    obtain ⟨v, hv, m, hm⟩ := exists_standard_period_lift P γ.val t h y hy
    have hn' : (g * γ.val ^ (-n)) • (P • u) = (g : SL(2, ℝ)) • (P • x) := by
      change (((g : SL(2, ℝ)) * (γ.val : SL(2, ℝ)) ^ (-n)) : SL(2, ℝ)) • (P • u) = _
      rw [← hn, mul_smul, zpow_neg, inv_smul_smul]
    have hm' : (k * γ.val ^ (-m)) • (P • v) = (k : SL(2, ℝ)) • (P • y) := by
      change (((k : SL(2, ℝ)) * (γ.val : SL(2, ℝ)) ^ (-m)) : SL(2, ℝ)) • (P • v) = _
      rw [← hm, mul_smul, zpow_neg, inv_smul_smul]
    have hLevel : 1 / 2 ≤ Real.exp t := by
      have hOne := Real.exp_le_exp.mpr ht
      rw [Real.exp_zero] at hOne
      linarith only [hOne]
    have huv : P • u = P • v := by
      apply actual_wide_cusp_period_injective Γ P γ.val γ.property h (Real.exp t) hLevel
        ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      rw [← OrbitSurface.projection_smul Γ (g * γ.val ^ (-n)),
        ← OrbitSurface.projection_smul Γ (k * γ.val ^ (-m)) (P • v)]
      change OrbitSurface.projection Γ ((g * γ.val ^ (-n)) • (P • u)) =
        OrbitSurface.projection Γ ((k * γ.val ^ (-m)) • (P • v))
      rw [hn', hm', hz]
    have hDeck : g * γ.val ^ (-n) = k * γ.val ^ (-m) := by
      apply IsCancelSMul.right_cancel _ _ (P • v)
      rw [← huv, hn', huv, hm', hz]
    have hGK : (g : SL(2, ℝ)) = (k : SL(2, ℝ)) * (γ.val : SL(2, ℝ)) ^ (n - m) := by
      have he : g = k * γ.val ^ (n - m) := calc
        g = (g * γ.val ^ (-n)) * γ.val ^ n := by rw [mul_assoc, ← zpow_add]; simp
        _ = k * γ.val ^ (n - m) := by
          rw [hDeck, mul_assoc, ← zpow_add, show -m + n = n - m by omega]
      exact congrArg Subtype.val he
    rw [framedOpenHoroball_eq_height_image, framedOpenHoroball_eq_height_image, hGK]
    ext w
    constructor
    · rintro ⟨z', hz', rfl⟩
      refine ⟨((n - m : ℤ) : ℝ) +ᵥ z', ?_, ?_⟩
      · change Real.exp t < (((n - m : ℤ) : ℝ) +ᵥ z').im
        rwa [UpperHalfPlane.vadd_im]
      · dsimp only
        rw [mul_smul, mul_smul, mul_smul, framed_parabolic_zpow P γ.val 1 h, mul_one]
    · rintro ⟨z', hz', rfl⟩
      refine ⟨(-((n - m : ℤ) : ℝ)) +ᵥ z', ?_, ?_⟩
      · change Real.exp t < ((-((n - m : ℤ) : ℝ)) +ᵥ z').im
        rwa [UpperHalfPlane.vadd_im]
      · dsimp only
        rw [mul_smul, mul_smul, mul_smul, framed_parabolic_zpow P γ.val 1 h, mul_one,
          ← add_vadd, add_neg_cancel, zero_vadd]

/-- Deck lifts from distinct original primitive cusp classes are disjoint. -/
theorem distinct_standard_cusp_lifts_disjoint
    (P Q : SL(2, ℝ)) (γ δ : primitiveParabolics Γ) (t : ℝ) (ht : 0 ≤ t)
    (hP : inFrame P γ.val = unipotent 1 ∨ inFrame P γ.val = -unipotent 1)
    (hQ : inFrame Q δ.val = unipotent 1 ∨ inFrame Q δ.val = -unipotent 1)
    (hDistinct : ¬ ∃ b : Γ, δ.val = b * γ.val * b⁻¹ ∨ δ.val = b * γ.val⁻¹ * b⁻¹)
    (g k : Γ) :
    Disjoint (framedOpenHoroball ((g : SL(2, ℝ)) * P) t)
      (framedOpenHoroball ((k : SL(2, ℝ)) * Q) t) := by
  have hLevel : 1 / 2 ≤ Real.exp t := by
    have hOne := Real.exp_le_exp.mpr ht
    rw [Real.exp_zero] at hOne
    linarith only [hOne]
  have hDis := actual_distinct_wide_cusp_disjoint Γ P Q γ.val δ.val γ.property δ.property
    hP hQ hDistinct (Real.exp t) hLevel
  rw [← image_framedOpenHoroball_eq_period Γ P t γ.val hP,
    ← image_framedOpenHoroball_eq_period Γ Q t δ.val hQ] at hDis
  rw [← smul_image_framedOpenHoroball, ← smul_image_framedOpenHoroball]
  apply Set.disjoint_left.mpr
  rintro w ⟨z, hz, he⟩ ⟨y, hy, he'⟩
  have hZ : OrbitSurface.projection Γ w = OrbitSurface.projection Γ z := by
    rw [← he]
    exact OrbitSurface.projection_smul Γ g z
  have hY : OrbitSurface.projection Γ w = OrbitSurface.projection Γ y := by
    rw [← he']
    exact OrbitSurface.projection_smul Γ k y
  exact Set.disjoint_left.mp hDis ⟨z, hz, hZ.symm⟩ ⟨y, hy, hY.symm⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
