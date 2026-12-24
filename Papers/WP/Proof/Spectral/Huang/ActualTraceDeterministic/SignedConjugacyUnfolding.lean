import Papers.WP.Proof.Local.CosetUnfolding.SignedIntegral
import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The original diagonal deck sum unfolds along a conjugacy class
on an actual hyperbolic quotient, preserving the signed kernel. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic

open Set MeasureTheory WP.V5.Local.CosetUnfolding
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups Pointwise

private theorem conjugacy_eq_iff_leftCoset_eq {Γ : Type*} [Group Γ] (a g u : Γ) :
    g*a*g⁻¹ = u*a*u⁻¹ ↔
      (QuotientGroup.mk g : Γ ⧸ Subgroup.centralizer {a}) = QuotientGroup.mk u := by
  rw [QuotientGroup.eq, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro he
    calc
      (g⁻¹*u)*a = g⁻¹*(u*a*u⁻¹)*u := by group
      _ = g⁻¹*(g*a*g⁻¹)*u := by rw [he]
      _ = a*(g⁻¹*u) := by group
  · intro he
    calc
      g*a*g⁻¹ = g*(a*(g⁻¹*u))*u⁻¹ := by group
      _ = g*((g⁻¹*u)*a)*u⁻¹ := by rw [he]
      _ = u*a*u⁻¹ := by group

private def conjugacyOrbitEquiv {Γ : Type*} [Group Γ] (a : Γ) :
    (Γ ⧸ Subgroup.centralizer {a}) ≃ {b : Γ // ∃ g : Γ, b = g*a*g⁻¹} :=
  Equiv.ofBijective (fun q => ⟨q.out*a*q.out⁻¹,⟨q.out,rfl⟩⟩) (by
    constructor
    · intro q r hr
      have h := (conjugacy_eq_iff_leftCoset_eq a q.out r.out).mp (congrArg Subtype.val hr)
      simpa only [QuotientGroup.out_eq'] using h
    · rintro ⟨b,g,rfl⟩
      let q : Γ ⧸ Subgroup.centralizer {a} := QuotientGroup.mk g
      refine ⟨q, Subtype.ext ?_⟩
      exact (conjugacy_eq_iff_leftCoset_eq a q.out g).mpr (QuotientGroup.out_eq' q))

variable (Γ : Subgroup SL(2, ℝ))

/-- The original pointwise deck sum of a conjugacy class is the periodized
row over left cosets of its actual centralizer. -/
theorem deck_conjugacy_class_tsum_cosets (a : Γ) (K : ℝ → ℝ) (z : ℍ) :
    (∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹}, K (dist z (d.val • z))) =
      ∑' q : Γ ⧸ Subgroup.centralizer ({a} : Set Γ),
        K (dist (q.out⁻¹ • z) (a • (q.out⁻¹ • z))) := by
  rw [← (conjugacyOrbitEquiv a).tsum_eq]
  apply tsum_congr
  intro q
  apply congrArg K
  change dist z ((q.out*a*q.out⁻¹) • z) = dist (q.out⁻¹ • z) (a • (q.out⁻¹ • z))
  rw [mul_smul, mul_smul]
  calc
    dist z (q.out • (a • (q.out⁻¹ • z))) =
        dist (q.out • (q.out⁻¹ • z)) (q.out • (a • (q.out⁻¹ • z))) := by
      rw [smul_inv_smul]
    _ = _ := (isometry_smul ℍ (q.out : SL(2,ℝ))).dist_eq _ _

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The literal signed contribution of an actual conjugacy class. A
weight on the original quotient, in particular the common truncation,
is preserved through the unfolding. -/
theorem signed_deck_conjugacy_class_unfolding (a : Γ)
    (K : ℝ → ℝ) (hK : Measurable K)
    (w : OrbitSurface Γ → ℝ) (hw : Measurable w)
    (t : Set ℍ) (ht : IsFundamentalDomain (Subgroup.centralizer ({a} : Set Γ)) t volume)
    (hi : IntegrableOn (fun z : ℍ => w (OrbitSurface.projection Γ z) *
      K (dist z (a • z))) t volume) :
    let classTerm (z : ℍ) := ∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
      w (OrbitSurface.projection Γ z) * K (dist z (d.val • z))
    IntegrableOn classTerm (OrbitSurface.fundamentalDomain Γ) volume ∧
      (∫ z in OrbitSurface.fundamentalDomain Γ, classTerm z) =
        ∫ z in t, w (OrbitSurface.projection Γ z) * K (dist z (a • z)) := by
  intro classTerm
  let C := Subgroup.centralizer ({a} : Set Γ)
  let F (z : ℍ) := w (OrbitSurface.projection Γ z) * K (dist z (a • z))
  have hMeas : Measurable F := (hw.comp (OrbitSurface.measurable_projection Γ)).mul
    (hK.comp (continuous_id.dist (continuous_const_smul (a : SL(2, ℝ)))).measurable)
  have hIso (g : Γ) : Isometry (fun z : ℍ => g • z) := isometry_smul ℍ (g : SL(2, ℝ))
  have hInv (g : C) (z : ℍ) : F (g • z) = F z := by
    have hComm := Subgroup.mem_centralizer_singleton_iff.mp g.property
    change w (OrbitSurface.projection Γ ((g:Γ) • z)) *
      K (dist ((g:Γ) • z) (a • ((g:Γ) • z))) = F z
    rw [OrbitSurface.projection_smul,← mul_smul,← hComm,mul_smul,(hIso (g:Γ)).dist_eq]
  let cosetTerm (z : ℍ) := ∑' q : Γ ⧸ C, F (q.out⁻¹ • z)
  have hTerm (z : ℍ) : classTerm z = cosetTerm z := by
    let e := conjugacyOrbitEquiv a
    change (∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
      w (OrbitSurface.projection Γ z) * K (dist z (d.val • z))) = _
    rw [← e.tsum_eq]
    apply tsum_congr
    intro q
    change w (OrbitSurface.projection Γ z) * K (dist z ((q.out*a*q.out⁻¹) • z)) =
      w (OrbitSurface.projection Γ (q.out⁻¹ • z)) * K (dist (q.out⁻¹ • z) (a • (q.out⁻¹ • z)))
    rw [OrbitSurface.projection_smul, mul_smul, mul_smul]
    congr 2
    calc
      dist z (q.out • (a • (q.out⁻¹ • z))) =
          dist (q.out • (q.out⁻¹ • z)) (q.out • (a • (q.out⁻¹ • z))) := by rw [smul_inv_smul]
      _ = _ := (hIso q.out).dist_eq _ _
  obtain ⟨hInt,hEq⟩ := integral_tsum_coset_unfolding C
    (OrbitSurface.isFundamentalDomain Γ) ht F hMeas hInv hi
  refine ⟨hInt.congr_fun (fun z _ => (hTerm z).symm)
    (OrbitSurface.measurable_fundamentalDomain Γ), ?_⟩
  exact (setIntegral_congr_fun (OrbitSurface.measurable_fundamentalDomain Γ)
    (fun z _ => hTerm z)).trans hEq

open scoped ENNReal

/-- Nonnegative conjugacy-class unfolding preserves the same physical cutoff
on the actual quotient and the actual centralizer fundamental domain. -/
theorem weighted_nonnegative_deck_conjugacy_class_unfolding (a : Γ)
    (K : ℝ → ℝ≥0∞) (hK : Measurable K)
    (w : OrbitSurface Γ → ℝ≥0∞) (hw : Measurable w)
    (t : Set ℍ) (ht : IsFundamentalDomain (Subgroup.centralizer ({a} : Set Γ)) t volume) :
    (∫⁻ z in OrbitSurface.fundamentalDomain Γ,
      ∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
        w (OrbitSurface.projection Γ z) * K (dist z (d.val • z))) =
        ∫⁻ z in t, w (OrbitSurface.projection Γ z) * K (dist z (a • z)) := by
  let C := Subgroup.centralizer ({a} : Set Γ)
  let F (z : ℍ) := w (OrbitSurface.projection Γ z) * K (dist z (a • z))
  have hMeas : Measurable F := (hw.comp (OrbitSurface.measurable_projection Γ)).mul
    (hK.comp (continuous_id.dist (continuous_const_smul (a : SL(2, ℝ)))).measurable)
  have hIso (g : Γ) : Isometry (fun z : ℍ => g • z) := isometry_smul ℍ (g : SL(2, ℝ))
  have hInv (g : C) (z : ℍ) : F (g • z) = F z := by
    have hComm := Subgroup.mem_centralizer_singleton_iff.mp g.property
    change w (OrbitSurface.projection Γ ((g : Γ) • z)) *
      K (dist ((g : Γ) • z) (a • ((g : Γ) • z))) = F z
    rw [OrbitSurface.projection_smul,← mul_smul,← hComm,mul_smul,(hIso (g : Γ)).dist_eq]
  have hSum (z : ℍ) :
      (∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
        w (OrbitSurface.projection Γ z) * K (dist z (d.val • z))) =
        ∑' q : Γ ⧸ C, F (q.out⁻¹ • z) := by
    rw [← (conjugacyOrbitEquiv a).tsum_eq]
    apply tsum_congr
    intro q
    change w (OrbitSurface.projection Γ z) * K (dist z ((q.out*a*q.out⁻¹) • z)) =
      w (OrbitSurface.projection Γ (q.out⁻¹ • z)) * K (dist (q.out⁻¹ • z) (a • (q.out⁻¹ • z)))
    rw [OrbitSurface.projection_smul,mul_smul,mul_smul]
    congr 2
    calc
      dist z (q.out • (a • (q.out⁻¹ • z))) =
          dist (q.out • (q.out⁻¹ • z)) (q.out • (a • (q.out⁻¹ • z))) := by
        rw [smul_inv_smul]
      _ = _ := (hIso q.out).dist_eq _ _
  simp_rw [hSum]
  exact lintegral_tsum_coset_unfolding C (OrbitSurface.isFundamentalDomain Γ) ht F hMeas hInv

/-- A nonnegative deck conjugacy class unfolds on its actual
centralizer fundamental domain. -/
theorem nonnegative_deck_conjugacy_class_unfolding (a : Γ)
    (K : ℝ → ℝ≥0∞) (hK : Measurable K)
    (t : Set ℍ) (ht : IsFundamentalDomain (Subgroup.centralizer ({a} : Set Γ)) t volume) :
    (∫⁻ z in OrbitSurface.fundamentalDomain Γ,
      ∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹}, K (dist z (d.val • z))) =
        ∫⁻ z in t, K (dist z (a • z)) :=
  by
    simpa only [one_mul] using
      (weighted_nonnegative_deck_conjugacy_class_unfolding Γ a K hK
        (fun _ => 1) measurable_const t ht)

/-- For nonnegative kernels, absolute integrability of the weighted
actual class row is equivalent to absolute integrability in its actual
centralizer fundamental domain. The cutoff can have either sign. -/
theorem signed_deck_conjugacy_class_integrable_iff (a : Γ) (ha : a ≠ 1)
    (K : ℝ → ℝ) (hK : Measurable K) (hpos : ∀ r > 0, 0 ≤ K r)
    (hSum : ∀ z : ℍ, Summable (fun d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹} =>
      K (dist z (d.val • z))))
    (w : OrbitSurface Γ → ℝ) (hw : Measurable w)
    (t : Set ℍ) (ht : IsFundamentalDomain (Subgroup.centralizer ({a} : Set Γ)) t volume) :
    let row (z : ℍ) := ∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
      w (OrbitSurface.projection Γ z) * K (dist z (d.val • z))
    IntegrableOn row (OrbitSurface.fundamentalDomain Γ) ↔
      IntegrableOn (fun z : ℍ => w (OrbitSurface.projection Γ z) * K (dist z (a • z))) t := by
  intro row
  let D := OrbitSurface.fundamentalDomain Γ
  let W := fun z : ℍ => w (OrbitSurface.projection Γ z)
  let F := fun z : ℍ => W z * K (dist z (a • z))
  let k : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (K r)
  let v : OrbitSurface Γ → ℝ≥0∞ := fun p => ENNReal.ofReal |w p|
  have hRow : Measurable row :=
    Measurable.tsum (fun d => (hw.comp (OrbitSurface.measurable_projection Γ)).mul
      (hK.comp (continuous_id.dist (continuous_const_smul (d.val : SL(2,ℝ)))).measurable))
  have hF : Measurable F := (hw.comp (OrbitSurface.measurable_projection Γ)).mul
    (hK.comp (continuous_id.dist (continuous_const_smul (a : SL(2,ℝ)))).measurable)
  have hDist (b : Γ) (hb : b ≠ 1) (z : ℍ) : 0 < dist z (b • z) := by
    apply dist_pos.mpr
    intro he
    exact hb (IsCancelSMul.right_cancel _ _ z (by rw [one_smul]; exact he.symm))
  have hd (d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹}) (z : ℍ) : 0 < dist z (d.val • z) := by
    obtain ⟨g,hg⟩ := d.property
    apply hDist _ _ z
    rw [hg]
    change (MulAut.conj g) a ≠ 1
    intro hh
    apply ha ((MulAut.conj g).injective ?_)
    rwa [map_one]
  have hEnorm (z : ℍ) (r : ℝ) (hr : 0 < r) : ‖W z * K r‖ₑ =
      v (OrbitSurface.projection Γ z) * k r := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos r hr)]
    exact ENNReal.ofReal_mul (abs_nonneg _)
  have hAbs (z : ℍ) :
      ‖row z‖ₑ = ∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
        v (OrbitSurface.projection Γ z) * k (dist z (d.val • z)) := by
    let L (d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹}) := K (dist z (d.val • z))
    let M := ∑' d, L d
    have hM : 0 ≤ M := tsum_nonneg (fun d => hpos _ (hd d z))
    have hRowEq : row z = W z * M := tsum_mul_left
    rw [hRowEq, ← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM,
      ENNReal.ofReal_mul (abs_nonneg _), ENNReal.tsum_mul_left]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun d => hpos _ (hd d z)) (hSum z)]
  have hLin : (∫⁻ z in D, ‖row z‖ₑ) = ∫⁻ z in t, ‖F z‖ₑ := calc
    _ = ∫⁻ z in D, ∑' d : {b : Γ // ∃ g : Γ, b = g*a*g⁻¹},
        v (OrbitSurface.projection Γ z) * k (dist z (d.val • z)) :=
      lintegral_congr hAbs
    _ = ∫⁻ z in t, v (OrbitSurface.projection Γ z) * k (dist z (a • z)) :=
      weighted_nonnegative_deck_conjugacy_class_unfolding Γ a k (ENNReal.measurable_ofReal.comp hK)
        v (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hw)) t ht
    _ = _ := lintegral_congr (fun z => (hEnorm z _ (hDist a ha z)).symm)
  refine ⟨fun h => ⟨hF.aestronglyMeasurable, ?_⟩, fun h => ⟨hRow.aestronglyMeasurable, ?_⟩⟩
  · change (∫⁻ z in t, ‖F z‖ₑ) < ⊤
    rw [← hLin]
    exact h.2
  · change (∫⁻ z in D, ‖row z‖ₑ) < ⊤
    rw [hLin]
    exact h.2


end WP.V5.Spectral.ActualTraceDeterministic
