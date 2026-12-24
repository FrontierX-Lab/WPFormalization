import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrbifoldAtlasOverlap
import Mathlib.GroupTheory.Coset.Basic

/-! Orbifold unfolding from a discrete action to a subgroup action with the
same marked measure, using the finite stabilizers of both charts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Set MeasureTheory
open scoped Pointwise ENNReal

namespace WP.V5.BoundaryRelabelProposal

variable {K X Q Z : Type*} [Group K] [Countable K] [MulAction K X]
  [MeasurableSpace X] [MeasurableSpace Z]

omit [Countable K] [MeasurableSpace X] [MeasurableSpace Z] in
private theorem subgroup_translate_count (H : Subgroup K) (ρ : X → Z)
    (hρ : ∀ x y, ρ x = ρ y ↔ ∃ h : H, h • x = y)
    (V : Set X) (L : Subgroup H) [Finite L]
    (hInv : ∀ l : L, (fun x : X => l.val • x) '' V = V)
    (hSep : ∀ h : H, h ∉ L → Disjoint ((fun x : X => h • x) '' V) V)
    (B : Set Z) (hB : B ⊆ ρ '' V) (x : X) :
    (∑' h : H, (V ∩ ρ ⁻¹' B).indicator (1 : X → ℝ≥0∞) (h • x)) =
      (Nat.card L : ℝ≥0∞) * B.indicator (1 : Z → ℝ≥0∞) (ρ x) := by
  classical
  have hFib (h : H) : ρ (h • x) = ρ x := ((hρ x (h • x)).mpr ⟨h, rfl⟩).symm
  by_cases hx : ρ x ∈ B
  · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
    have hTerm (h : H) : (V ∩ ρ ⁻¹' B).indicator (1 : X → ℝ≥0∞) (h • x) =
        ((fun y : X => h⁻¹ • y) '' V).indicator (1 : X → ℝ≥0∞) x := by
      have he : h • x ∈ V ∩ ρ ⁻¹' B ↔ x ∈ (fun y : X => h⁻¹ • y) '' V := by
        constructor
        · intro hy
          exact ⟨h • x, hy.1, inv_smul_smul h x⟩
        · rintro ⟨y, hy, he⟩
          have hyx : h • x = y := by rw [← he, smul_inv_smul]
          refine ⟨hyx ▸ hy, ?_⟩
          change ρ (h • x) ∈ B
          rwa [hFib h]
      simp only [indicator_apply, he, Pi.one_apply]
    simp_rw [hTerm]
    calc
      _ = ∑' h : H, ((fun y : X => h • y) '' V).indicator (1 : X → ℝ≥0∞) x :=
        (Equiv.inv H).tsum_eq _
      _ = _ := orbitChart_translateCount ρ hρ V L hInv hSep (hB hx)
  · rw [indicator_of_notMem hx, mul_zero]
    calc
      _ = ∑' _ : H, (0 : ℝ≥0∞) := tsum_congr fun h =>
        indicator_of_notMem (fun hy => hx (hFib h ▸ hy.2)) _
      _ = 0 := tsum_zero

/-- An original nonnegative orbit sum supported in one subgroup chart has
exactly the unfolded measure inside a parent chart above that support. -/
theorem orbitChart_coset_indicator_unfold
    (μ : Measure X) (H : Subgroup K) (π : X → Q) (ρ : X → Z) (p : Z → Q)
    (hπρ : ∀ x, π x = p (ρ x))
    (hπ : ∀ x y, π x = π y ↔ ∃ g : K, g • x = y)
    (hρ : ∀ x y, ρ x = ρ y ↔ ∃ h : H, h • x = y)
    (hρM : Measurable ρ) (hPres : ∀ g : K, MeasurePreserving (fun x : X => g • x) μ μ)
    (U V : Set X) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (L : Subgroup K) (J : Subgroup H) [Finite L] [Finite J]
    (hUI : ∀ l : L, (fun x : X => l.val • x) '' U = U)
    (hUS : ∀ g : K, g ∉ L → Disjoint ((fun x : X => g • x) '' U) U)
    (hVI : ∀ j : J, (fun x : X => j.val • x) '' V = V)
    (hVS : ∀ h : H, h ∉ J → Disjoint ((fun x : X => h • x) '' V) V)
    (B : Set Z) (hBM : MeasurableSet B) (hBV : B ⊆ ρ '' V) (hBU : p '' B ⊆ π '' U) :
    ((Nat.card L : ℝ≥0∞))⁻¹ *
        (∫⁻ x in U, ∑' c : K ⧸ H,
          B.indicator (1 : Z → ℝ≥0∞) (ρ (c.out⁻¹ • x)) ∂μ) =
      ((Nat.card J : ℝ≥0∞))⁻¹ * μ (V ∩ ρ ⁻¹' B) := by
  classical
  let S := V ∩ ρ ⁻¹' B
  have hS : MeasurableSet S := hV.inter (hBM.preimage hρM)
  let f (g : K) (x : X) := S.indicator (1 : X → ℝ≥0∞) (g • x)
  let t (g : K) : Set X := (fun x : X => g • x) '' U
  have ht (g : K) : MeasurableSet (t g) := by
    have he : t g = (fun x : X => g⁻¹ • x) ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change g⁻¹ • (g • y) ∈ U
        rwa [inv_smul_smul]
      · intro hx
        exact ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩
    exact he ▸ hU.preimage (hPres g⁻¹).measurable
  have hf (g : K) : Measurable (f g) :=
    (measurable_const.indicator hS).comp (hPres g).measurable
  have hInt (g : K) : (∫⁻ x in U, f g x ∂μ) =
      ∫⁻ x in S, (t g).indicator (1 : X → ℝ≥0∞) x ∂μ := by
    have he : (fun x : X => g • x) ⁻¹' (S ∩ t g) = U ∩ (fun x : X => g • x) ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨hx, y, hy, he⟩
        have hxy : y = x := by
          simpa only [inv_smul_smul] using congrArg (fun z : X => g⁻¹ • z) he
        exact ⟨hxy ▸ hy, hx⟩
      · rintro ⟨hx, hy⟩
        exact ⟨hy, x, hx, rfl⟩
    have hInd : f g = ((fun x : X => g • x) ⁻¹' S).indicator (1 : X → ℝ≥0∞) := by
      ext x
      simp only [f, indicator_apply, Pi.one_apply, mem_preimage]
    rw [hInd, lintegral_indicator_one (hS.preimage (hPres g).measurable),
      Measure.restrict_apply (hS.preimage (hPres g).measurable), inter_comm,
      ← he, ← Measure.map_apply (hPres g).measurable (hS.inter (ht g)), (hPres g).map_eq,
      lintegral_indicator_one (ht g), Measure.restrict_apply (ht g), inter_comm]
  have hUfold : (∫⁻ x in U, ∑' g : K, f g x ∂μ) = (Nat.card L : ℝ≥0∞) * μ S := by
    rw [lintegral_tsum (fun g => (hf g).aemeasurable)]
    simp_rw [hInt]
    rw [← lintegral_tsum (μ := μ.restrict S) (f := fun g => (t g).indicator (1 : X → ℝ≥0∞))
      (fun g => (measurable_const.indicator (ht g)).aemeasurable)]
    calc
      _ = ∫⁻ _ in S, (Nat.card L : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hS] with x hx
        exact orbitChart_translateCount π hπ U L hUI hUS (hBU ⟨ρ x, hx.2, (hπρ x).symm⟩)
      _ = _ := setLIntegral_const _ _
  let : Countable (K ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  let e : (K ⧸ H) × H ≃ K := Equiv.ofBijective (fun ch => (ch.2 : K) * ch.1.out⁻¹) (by
    have hCoset (c : K ⧸ H) (h : H) :
        QuotientGroup.mk (s := H) (((h : K) * c.out⁻¹)⁻¹) = c := by
      rw [mul_inv_rev, inv_inv]
      calc
        _ = QuotientGroup.mk (s := H) c.out := by
          apply QuotientGroup.eq.mpr
          convert h.property using 1
          group
        _ = c := Quotient.out_eq c
    constructor
    · rintro ⟨c, h⟩ ⟨d, k⟩ he
      obtain rfl : c = d := (hCoset c h).symm.trans ((congrArg
        (fun g : K => QuotientGroup.mk (s := H) g⁻¹) he).trans (hCoset d k))
      exact congrArg (c, ·) (Subtype.ext (mul_right_cancel he))
    · intro g
      let c := QuotientGroup.mk (s := H) g⁻¹
      have hc : g * c.out ∈ H := by
        simpa only [inv_inv] using QuotientGroup.eq.mp (Quotient.out_eq c).symm
      exact ⟨(c, ⟨g * c.out, hc⟩), mul_inv_cancel_right g c.out⟩)
  have hIndex (x : X) : (∑' g : K, f g x) = (Nat.card J : ℝ≥0∞) *
      ∑' c : K ⧸ H, B.indicator (1 : Z → ℝ≥0∞) (ρ (c.out⁻¹ • x)) := by
    classical
    rw [← e.tsum_eq (fun g : K => f g x), ENNReal.tsum_prod']
    have hTerm (c : K ⧸ H) : (∑' h : H, f (e (c, h)) x) =
        (Nat.card J : ℝ≥0∞) * B.indicator (1 : Z → ℝ≥0∞) (ρ (c.out⁻¹ • x)) := by
      have hApply (h : H) : f (e (c, h)) x = S.indicator (1 : X → ℝ≥0∞)
          (h • (c.out⁻¹ • x)) := by
        have he : e (c, h) = (h : K) * c.out⁻¹ := rfl
        simp only [f, he, mul_smul, Subgroup.smul_def]
      simp_rw [hApply]
      exact subgroup_translate_count H ρ hρ V J hVI hVS B hBV _
    simp_rw [hTerm]
    exact ENNReal.tsum_mul_left
  simp_rw [hIndex] at hUfold
  have hMeas : Measurable (fun x : X => ∑' c : K ⧸ H,
      B.indicator (1 : Z → ℝ≥0∞) (ρ (c.out⁻¹ • x))) :=
    Measurable.tsum fun c => (measurable_const.indicator hBM).comp (hρM.comp (hPres _).measurable)
  rw [lintegral_const_mul _ hMeas] at hUfold
  have hL₀ : (Nat.card L : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := L)).ne'
  have hJ₀ : (Nat.card J : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := J)).ne'
  calc
    _ = ((Nat.card L : ℝ≥0∞)⁻¹ * (Nat.card J : ℝ≥0∞)⁻¹) *
        ((Nat.card J : ℝ≥0∞) * (∫⁻ x in U, ∑' c : K ⧸ H,
          B.indicator (1 : Z → ℝ≥0∞) (ρ (c.out⁻¹ • x)) ∂μ)) := by
      rw [mul_assoc, ← mul_assoc (Nat.card J : ℝ≥0∞)⁻¹,
        ENNReal.inv_mul_cancel hJ₀ (ENNReal.natCast_ne_top _), one_mul]
    _ = _ := by
      rw [hUfold, mul_comm (Nat.card L : ℝ≥0∞)⁻¹, mul_assoc,
        ← mul_assoc (Nat.card L : ℝ≥0∞)⁻¹,
        ENNReal.inv_mul_cancel hL₀ (ENNReal.natCast_ne_top _), one_mul]

end WP.V5.BoundaryRelabelProposal
