import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEmbeddedCyclicGreenCutout
import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Papers.WP.Proof.Geometry.HyperbolicNormalizer

/-! Full primitive cyclic end contributions on the real initial line,
with all nonzero repetitions and the exact embedded cutout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicThin
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Spectral.SchulzeExact

variable {Γ : Subgroup SL(2, ℝ)}

private abbrev NonzeroPeriod := {n : ℤ // n ≠ 0}

/-- The actual conjugate deck element defined by a cyclic coset and a nonzero period. -/
def originalCyclicDeckConjugate (γ : Γ) (p : (Γ ⧸ Subgroup.zpowers γ) × NonzeroPeriod) : Γ :=
  p.1.out * γ^(p.2 : ℤ) * p.1.out⁻¹

private theorem cyclicDeckMap_injective (γ : Γ)
    (hPow : Function.Injective (fun n : ℤ => γ^n))
    (hCent : ∀ n : NonzeroPeriod, Subgroup.centralizer ({γ^(n : ℤ)} : Set Γ) = Subgroup.zpowers γ)
    (hNormal : ∀ g : Γ, Commute γ (g*γ*g⁻¹) → Commute g γ) :
    Function.Injective (originalCyclicDeckConjugate γ) := by
  rintro ⟨p,n⟩ ⟨q,m⟩ he
  let g := q.out⁻¹*p.out
  have hEq : g*γ^(n : ℤ)*g⁻¹ = γ^(m : ℤ) := calc
    _ = q.out⁻¹ * originalCyclicDeckConjugate γ (p,n) * q.out := by dsimp [g,originalCyclicDeckConjugate]; group
    _ = q.out⁻¹ * originalCyclicDeckConjugate γ (q,m) * q.out := by rw [he]
    _ = _ := by dsimp [originalCyclicDeckConjugate]; group
  have hComm : Commute (g*γ*g⁻¹) (γ^(m : ℤ)) := by
    have h₀ := ((Commute.refl γ).zpow_right (n : ℤ)).map (MulAut.conj g).toMonoidHom
    change Commute (g*γ*g⁻¹) (g*γ^(n : ℤ)*g⁻¹) at h₀
    rwa [hEq] at h₀
  have hMem : g*γ*g⁻¹ ∈ Subgroup.zpowers γ := by
    apply (congrArg (fun U : Subgroup Γ => g*γ*g⁻¹ ∈ U) (hCent m)).mp
    exact Subgroup.mem_centralizer_singleton_iff.mpr hComm.eq
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hMem
  have hg : Commute g γ := hNormal g (by rw [← hk]; exact (Commute.refl γ).zpow_right k)
  have hPower : γ^(n : ℤ) = γ^(m : ℤ) := by
    simpa only [(hg.zpow_right (n : ℤ)).eq,mul_assoc,mul_inv_cancel,mul_one] using hEq
  have hnm : n = m := Subtype.ext (hPow hPower)
  have hOne : (1 : ℤ) ≠ 0 := by norm_num
  have hgH : g ∈ Subgroup.zpowers γ := by
    rw [← hCent ⟨1,hOne⟩,Subgroup.mem_centralizer_singleton_iff,zpow_one]
    exact hg.eq
  have hqp : (QuotientGroup.mk q.out : Γ ⧸ Subgroup.zpowers γ) = QuotientGroup.mk p.out :=
    QuotientGroup.eq.mpr hgH
  have hpq : p = q := by simpa only [QuotientGroup.out_eq'] using hqp.symm
  exact Prod.ext hpq hnm

private theorem cyclicDeckMap_dist (γ : Γ) (q : Γ ⧸ Subgroup.zpowers γ) (n : NonzeroPeriod)
    (z : ℍ) : dist z (originalCyclicDeckConjugate γ (q,n) • z) =
      dist (q.out⁻¹ • z) (γ^(n : ℤ) • (q.out⁻¹ • z)) := by
  dsimp only [originalCyclicDeckConjugate]
  rw [mul_smul,mul_smul]
  calc
    _ = dist (q.out • (q.out⁻¹ • z)) (q.out • (γ^(n : ℤ) • (q.out⁻¹ • z))) := by
      rw [smul_inv_smul]
    _ = _ := (OrbitSurface.isometry_action Γ q.out).dist_eq _ _

/-- Literal unit-width primitive cusp periods and their true centralizers
give the complete, oriented cyclic subseries in the original deck. -/
theorem original_unit_cusp_cyclic_power_data [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ))
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    Function.Injective (fun n : ℤ => γ^n) ∧
      (∀ n : NonzeroPeriod, Subgroup.centralizer ({γ^(n : ℤ)} : Set Γ) = Subgroup.zpowers γ) ∧
      (∀ g : Γ, Commute γ (g*γ*g⁻¹) → Commute g γ) := by
  refine ⟨?_,fun n => actual_unit_cusp_centralizer_power Γ P γ hγ hForm n.val n.property,
    fun g => commute_of_commute_conjugate_parabolic Γ g γ hγ.1 hγ.2.1⟩
  intro n m he
  have hAt := congrArg (fun g : Γ => (g : SL(2,ℝ)) • (P • UpperHalfPlane.I)) he
  simp only [Subgroup.coe_zpow,framed_parabolic_zpow P γ 1 hForm,mul_one] at hAt
  have hRe := congrArg UpperHalfPlane.re ((isometry_smul ℍ P).injective hAt)
  simp only [UpperHalfPlane.vadd_re] at hRe
  exact_mod_cast (add_right_cancel hRe)

/-- Every nonzero actual primitive hyperbolic period has the literal
marked-waist cyclic centralizer and has no other signed period label. -/
theorem original_hyperbolic_cyclic_power_data [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ) :
    Function.Injective (fun n : ℤ => γ^n) ∧
      (∀ n : NonzeroPeriod, Subgroup.centralizer ({γ^(n : ℤ)} : Set Γ) = Subgroup.zpowers γ) ∧
      (∀ g : Γ, Commute γ (g*γ*g⁻¹) → Commute g γ) := by
  refine ⟨?_,?_,fun g => commute_of_commute_conjugate_hyperbolic Γ g γ hγ⟩
  · intro n m he
    let A := (γ : SL(2, ℝ))
    let D := hyperbolicAxis A hγ
    let L := translationLength A
    have hAt := congrArg (fun g : Γ => (g : SL(2, ℝ)) • D 0) he
    simp only [Subgroup.coe_zpow] at hAt
    change A^n • D 0 = A^m • D 0 at hAt
    rw [zpow_smul_axis A D L (hyperbolicAxis_translates A hγ),
      zpow_smul_axis A D L (hyperbolicAxis_translates A hγ), zero_add, zero_add] at hAt
    have hEq : (n : ℝ)*L = (m : ℝ)*L := (isometry_hyperbolicAxis A hγ).injective hAt
    exact_mod_cast (mul_right_cancel₀ (translationLength_pos A hγ).ne' hEq)
  · intro n
    let k := n.val.natAbs
    have hk : 0 < k := Int.natAbs_pos.mpr n.property
    have hC := original_hyperbolic_repetition_centralizer γ hγ hPrim k hk
    rcases lt_or_ge n.val 0 with hlt | hge
    · have hn : n.val = -(k : ℤ) := Int.eq_neg_natAbs_of_nonpos hlt.le
      rw [hn,zpow_neg,zpow_natCast]
      ext g
      rw [Subgroup.mem_centralizer_singleton_iff,← hC,Subgroup.mem_centralizer_singleton_iff]
      exact Commute.inv_right_iff
    · have hn : n.val = (k : ℤ) := Int.eq_natAbs_of_nonneg hge
      simpa only [hn,zpow_natCast] using hC

set_option maxHeartbeats 750000 in
/-- The entire original subseries carried by a primitive cyclic end has
the same integrable cutoff complement as its complete physical cyclic
model. The sum ranges over all nonzero repetitions. -/
theorem actual_complete_cyclic_green_cutout [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hPow : Function.Injective (fun n : ℤ => γ^n))
    (hCent : ∀ n : NonzeroPeriod, Subgroup.centralizer ({γ^(n : ℤ)} : Set Γ) = Subgroup.zpowers γ)
    (hNormal : ∀ g : Γ, Commute γ (g*γ*g⁻¹) → Commute g γ)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (V : Set ℍ)
    (hV : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ h : Subgroup.zpowers γ, h • x = y)
    (χ : ℍ → ℝ) (hχ : Measurable χ) (hBound : ∀ x, ‖χ x‖ ≤ 1)
    (hOff : ∀ x ∉ V, χ x = 0) (hχInv : ∀ h : Subgroup.zpowers γ, ∀ x, χ (h • x) = χ x)
    (t : Set ℍ) (ht : IsFundamentalDomain (Subgroup.zpowers γ) t volume) :
    let K (u : ℝ) :=
      (freeHyperbolicGreenProfile (r : ℂ) u).re - (freeHyperbolicGreenProfile (w : ℂ) u).re
    let F (z : ℍ) := ∑' n : NonzeroPeriod, K (dist z (γ^(n : ℤ) • z))
    let R := actualCyclicScalarPeriodization (Subgroup.zpowers γ) (fun y => χ y^2 * F y)
    let J (z : ℍ) :=
      (∑' d : Set.range (originalCyclicDeckConjugate γ), K (dist z (d.val • z))) - R z
    IntegrableOn (fun z => (1 - χ z^2) * F z) t →
    (∀ x ∈ V, ∀ z : ℍ, OrbitSurface.projection Γ x = OrbitSurface.projection Γ z →
      R z = χ x^2 * F x) ∧
    (∀ z : ℍ, OrbitSurface.projection Γ z ∉ OrbitSurface.projection Γ '' V → R z = 0) ∧
    IntegrableOn J (OrbitSurface.fundamentalDomain Γ) ∧
    (∫ z in OrbitSurface.fundamentalDomain Γ, J z) = ∫ x in t, (1 - χ x^2) * F x := by
  intro K F R J hInt
  let H := Subgroup.zpowers γ
  let Q := Γ ⧸ H
  let T (z : ℍ) (p : Q × NonzeroPeriod) := K (dist z (originalCyclicDeckConjugate γ p • z))
  have hE : Function.Injective (originalCyclicDeckConjugate γ) := cyclicDeckMap_injective γ hPow hCent hNormal
  have hT (z : ℍ) : Summable (fun p : Q × NonzeroPeriod => ‖T z p‖) := by
    have h := (((actual_free_green_lift_abs_summable Γ r hr z z).add
      (actual_free_green_lift_abs_summable Γ w hw z z)).comp_injective hE)
    apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    let u := dist z (originalCyclicDeckConjugate γ p • z)
    change ‖(freeHyperbolicGreenProfile (r : ℂ) u).re -
      (freeHyperbolicGreenProfile (w : ℂ) u).re‖ ≤
      ‖freeHyperbolicGreenProfile (r : ℂ) u‖ + ‖freeHyperbolicGreenProfile (w : ℂ) u‖
    refine (norm_sub_le _ _).trans ?_
    simpa only [Real.norm_eq_abs] using add_le_add (Complex.abs_re_le_norm
      (freeHyperbolicGreenProfile (r : ℂ) u)) (Complex.abs_re_le_norm
      (freeHyperbolicGreenProfile (w : ℂ) u))
  have hEq (z : ℍ) (q : Q) (n : NonzeroPeriod) :
      T z (q,n) = K (dist (q.out⁻¹ • z) (γ^(n : ℤ) • (q.out⁻¹ • z))) :=
    congrArg K (cyclicDeckMap_dist γ q n z)
  have hAbs (z : ℍ) : Summable (fun q : Q => ‖F (q.out⁻¹ • z)‖) := by
    apply (hT z).prod.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro q
    have h₀ : F (q.out⁻¹ • z) = ∑' n, T z (q,n) := tsum_congr (fun n => (hEq z q n).symm)
    rw [h₀]
    exact norm_tsum_le_tsum_norm ((hT z).prod_factor q)
  have hGeo (z : ℍ) :
      (∑' d : Set.range (originalCyclicDeckConjugate γ), K (dist z (d.val • z))) =
        actualCyclicScalarPeriodization H F z := by
    let e := Equiv.ofInjective (originalCyclicDeckConjugate γ) hE
    rw [← e.tsum_eq]
    change (∑' p : Q × NonzeroPeriod, T z p) = ∑' q : Q, F (q.out⁻¹ • z)
    rw [(hT z).of_norm.tsum_prod]
    exact tsum_congr (fun q => tsum_congr (hEq z q))
  have hK : Measurable K :=
    (Complex.continuous_re.measurable.comp (free_hyperbolic_green_profile_measurable r hr)).sub
      (Complex.continuous_re.measurable.comp (free_hyperbolic_green_profile_measurable w hw))
  have hF : Measurable F := Measurable.tsum (fun n => hK.comp
    (continuous_id.dist (continuous_const_smul ((γ^(n : ℤ) : Γ) : SL(2, ℝ)))).measurable)
  have hFInv (b : H) (z : ℍ) : F (b • z) = F z := by
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp b.property
    apply tsum_congr
    intro n
    apply congrArg K
    change dist ((b : Γ) • z) (γ^(n : ℤ) • ((b : Γ) • z)) = dist z (γ^(n : ℤ) • z)
    have hC : Commute (b : Γ) (γ^(n : ℤ)) :=
      hm ▸ ((Commute.refl γ).zpow_zpow m (n : ℤ))
    rw [← mul_smul,← hC.eq,mul_smul,(OrbitSurface.isometry_action Γ (b : Γ)).dist_eq]
  refine ⟨fun x hx z he => (actual_embedded_cyclic_cutout_readout H V hV χ F hOff hχInv hFInv z).1 x hx he,
    fun z hz => (actual_embedded_cyclic_cutout_readout H V hV χ F hOff hχInv hFInv z).2 hz,?_⟩
  have hJ : J = fun z => actualCyclicScalarPeriodization H F z - R z := by
    funext z
    dsimp only [J]
    rw [hGeo]
  rw [hJ]
  exact actual_cyclic_complete_minus_cutout_integral H χ F hχ hF hBound hχInv hFInv hAbs t ht hInt

end WP.V5.Spectral.SchulzeExact
