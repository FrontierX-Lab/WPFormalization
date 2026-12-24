import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenCyclicOrbital
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenProfileMeasurable
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.SignedConjugacyUnfolding
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! The measured Green row of an actual original hyperbolic conjugacy class. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open Axial.PrimitiveRoots Axial.Uniqueness Axial.CyclicCoordinates
open WP.V5.Spectral.ActualTraceDeterministic

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The full original hyperbolic conjugacy class unfolds to the actual
primitive cyclic cover, with the exact physical Green weight. -/
theorem actual_green_hyperbolic_class_lintegral (s : ℝ) (hs : 1 < s)
    (a : Γ) (ha : 2 < |Matrix.trace (a : SL(2,ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ m : ℕ, 2 ≤ m → g^m ≠ a) (k : ℕ) (hk : 0 < k) :
    let K (r : ℝ) := ENNReal.ofReal (freeHyperbolicGreenProfile (s : ℂ) r).re
    let L := translationLength (a : SL(2,ℝ))
    let v := (k : ℝ)*L
    (∫⁻ z in OrbitSurface.fundamentalDomain Γ,
      ∑' d : {b : Γ // ∃ g : Γ, b = g*(a^k)*g⁻¹}, K (dist z (d.val • z))) =
        ENNReal.ofReal (L * Real.exp (-(s-1/2)*v) / ((2*s-1) * (2 * Real.sinh (v/2)))) := by
  dsimp only
  let A := (a : SL(2,ℝ))
  let Z := Subgroup.zpowers A
  let V := Subgroup.zpowers a
  letI : DiscreteTopology Z := cyclic_discreteTopology A ha
  letI : IsCancelSMul Z ℍ := cyclic_isCancelSMul A ha
  let D := OrbitSurface.fundamentalDomain Z
  let F := cyclicHyperbolicGreenKernel A ha s k
  let K (r : ℝ) := ENNReal.ofReal (freeHyperbolicGreenProfile (s : ℂ) r).re
  let L := translationLength A
  let v := (k : ℝ) * L
  have hv : 0 < v := mul_pos (by exact_mod_cast hk) (translationLength_pos A ha)
  have hZmap : V.map Γ.subtype = Z := MonoidHom.map_zpowers _ _
  let e : V ≃* Z :=
    (V.equivMapOfInjective Γ.subtype Subtype.val_injective).trans (MulEquiv.subgroupCongr hZmap)
  have he (b : V) (z : ℍ) : (e b) • z = b • z := rfl
  have hFV : IsFundamentalDomain V D volume := by
    refine IsFundamentalDomain.mk' (OrbitSurface.measurable_fundamentalDomain Z).nullMeasurableSet
      fun z => ?_
    obtain ⟨b,hb,hUnique⟩ := OrbitSurface.fundamentalDomain_existsUnique Z z
    refine ⟨e.symm b, ?_, ?_⟩
    · simpa only [← he,e.apply_symm_apply] using hb
    · intro c hc
      apply e.injective
      rw [e.apply_symm_apply]
      apply hUnique (e c)
      change (e c) • z ∈ D
      rw [he]
      exact hc
  have hCent : Subgroup.centralizer ({a^k} : Set Γ) = V := by
    ext b
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hb
      obtain ⟨m,hm⟩ := (commute_iff_zpow_of_primitive_root Γ (a^k) a ha hPrim k hk rfl b).mp hb
      exact ⟨m,hm.symm⟩
    · rintro ⟨m,rfl⟩
      exact ((Commute.refl a).zpow_left m).pow_right k
  have hFD : IsFundamentalDomain (Subgroup.centralizer ({a^k} : Set Γ)) D volume := by
    rw [hCent]
    exact hFV
  have hK : Measurable K := ENNReal.measurable_ofReal.comp
    (Complex.continuous_re.measurable.comp (free_hyperbolic_green_profile_measurable s hs))
  have hArea : MeasurePreserving (OrbitSurface.projection Z) (volume.restrict D)
      (OrbitSurface.area Z) :=
    ⟨OrbitSurface.measurable_projection Z,
      (OrbitSurface.area_eq_map_restrict Z (OrbitSurface.isFundamentalDomain Z)).symm⟩
  obtain ⟨hFi,hFint⟩ := actual_hyperbolic_green_orbital_row A ha s hs k hk
  have hFreal : Integrable (fun q => (F q).re) (OrbitSurface.area Z) := hFi.re
  have hFpos (q : OrbitSurface Z) : 0 ≤ (F q).re := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Z q
    change 0 ≤ (cyclicHyperbolicGreenKernel A ha s k (OrbitSurface.projection Z z)).re
    rw [cyclic_hyperbolic_green_projection]
    have hLow : v ≤ dist z ((A^k) • z) :=
      period_le_displacement (A^k) (hyperbolicAxis A ha) (isometry_hyperbolicAxis A ha) v hv
        (pow_smul_axis A (hyperbolicAxis A ha) L (hyperbolicAxis_translates A ha) k) z
    exact free_hyperbolic_green_profile_re_nonneg s _ hs (hv.trans_le hLow)
  have hFproj (z : ℍ) : K (dist z ((a^k : Γ) • z)) =
      ENNReal.ofReal (F (OrbitSurface.projection Z z)).re := by
    unfold F K
    rw [cyclic_hyperbolic_green_projection]
    rfl
  change (∫⁻ z in OrbitSurface.fundamentalDomain Γ,
    ∑' d : {b : Γ // ∃ g : Γ, b = g*(a^k)*g⁻¹}, K (dist z (d.val • z))) = _
  rw [nonnegative_deck_conjugacy_class_unfolding Γ (a^k) K hK D hFD]
  simp_rw [hFproj]
  have hMap := lintegral_map' (f := fun q : OrbitSurface Z => ENNReal.ofReal (F q).re)
    (hArea.map_eq.symm ▸ ENNReal.measurable_ofReal.comp_aemeasurable hFreal.aemeasurable)
      hArea.measurable.aemeasurable
  rw [← hMap,hArea.map_eq,← ofReal_integral_eq_lintegral_ofReal hFreal (ae_of_all _ hFpos)]
  change ENNReal.ofReal (∫ q, RCLike.re (F q) ∂OrbitSurface.area Z) = _
  rw [integral_re hFi,hFint]
  rfl

end WP.V5.Spectral.SchulzeExact
