import Papers.WP.Proof.Geometry.ActualOrbitBallArea
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Papers.WP.Proof.Geometry.FiniteAreaPrimitiveSpectrum
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! Select the original shortest simple curve on a finite-area surface
with no parabolic deck elements, directly from the actual length spectrum
and the original hyperbolic ball area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.Geometry.HyperbolicModel.ActualSurface

open WP.External.HyperbolicPacking
open Axial Axial.Classification Axial.PrimitiveRoots PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- An actual ball whose model area exceeds the full quotient area
has a nonidentity original deck displacement strictly below its diameter. -/
theorem exists_actual_short_deck_displacement (z : ℍ) (r : ℝ) (hr : 0 ≤ r)
    (hArea : OrbitSurface.area Γ univ < ENNReal.ofReal (2 * Real.pi * (Real.cosh r - 1))) :
    ∃ γ : Γ, γ ≠ 1 ∧ dist z (γ • z) < 2 * r := by
  by_contra! h
  have hb := OrbitSurface.area_ball_of_displacement Γ z r hr h
  exact (not_lt_of_ge (hb ▸ measure_mono (μ := OrbitSurface.area Γ)
    (subset_univ (ball (OrbitSurface.projection Γ z) r)))) hArea

/-- If every nonidentity deck element is hyperbolic, the original primitive
length spectrum selects a systole, and the systole projects injectively over
one physical period. -/
theorem exists_actual_simple_shortest_primitive (z : ℍ) (r : ℝ) (hr : 0 ≤ r)
    (hArea : OrbitSurface.area Γ univ < ENNReal.ofReal (2 * Real.pi * (Real.cosh r - 1)))
    (hHyperbolic : ∀ γ : Γ, γ ≠ 1 → 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    ∃ u : PrimitiveAxis (DeckGroup Γ) univ, u.period < 2 * r ∧
      (∀ γ : Γ, γ ≠ 1 → u.period ≤ translationLength γ) ∧
      InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period) := by
  have hFinite := ne_top_of_lt hArea
  obtain ⟨γ,hγ,hShort⟩ := exists_actual_short_deck_displacement Γ z r hr hArea
  obtain ⟨δ,k,hk,hPrimitive,hδ,_,hLength⟩ :=
    exists_primitive_root Γ γ (hHyperbolic γ hγ)
  have hδγ : translationLength δ ≤ translationLength γ := by
    rw [hLength]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact le_mul_of_one_le_left (translationLength_pos δ hδ).le hk1
  let u₀ := primitiveAxis Γ δ hδ hPrimitive
  have hu₀ : u₀.period < 2 * r := hδγ.trans_lt
    ((translationLength_le_displacement γ z).trans_lt hShort)
  let C := shortClassesOfFiniteArea Γ hFinite (2 * r)
  let c₀ := Classes.classOf Γ u₀
  have hc₀ : c₀ ∈ C := (mem_shortClassesOfFiniteArea Γ hFinite _ c₀).mpr
    ((Classes.period_class Γ u₀).trans_le hu₀.le)
  obtain ⟨c,_,hMin⟩ := Finset.exists_min_image C (Classes.length Γ) ⟨c₀,hc₀⟩
  let u := Classes.representative Γ c
  have hu : u.period < 2 * r := (hMin c₀ hc₀).trans_lt
    ((Classes.period_class Γ u₀).trans_lt hu₀)
  have hMinimal (η : Γ) (hη : η ≠ 1) : u.period ≤ translationLength η := by
    by_cases hBig : 2 * r ≤ translationLength η
    · exact hu.le.trans hBig
    · obtain ⟨ξ,m,hm,hPrim,hξ,_,hLen⟩ :=
        exists_primitive_root Γ η (hHyperbolic η hη)
      have hξη : translationLength ξ ≤ translationLength η := by
        rw [hLen]
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        exact le_mul_of_one_le_left (translationLength_pos ξ hξ).le hm1
      let v := primitiveAxis Γ ξ hξ hPrim
      let d := Classes.classOf Γ v
      have hv : v.period ≤ translationLength η := hξη
      have hp : (Classes.representative Γ d).period = v.period := Classes.period_class Γ v
      have hd : d ∈ C := (mem_shortClassesOfFiniteArea Γ hFinite _ d).mpr
        (hp.trans_le (hv.trans (le_of_not_ge hBig)))
      exact (hMin d hd).trans (hp.trans_le hv)
  refine ⟨u,hu,hMinimal,?_⟩
  intro t ht s hs he
  obtain ⟨η,hη⟩ := (OrbitSurface.projection_eq_iff Γ (u.axis t) (u.axis s)).mp he
  by_cases hη₀ : η = 1
  · exact u.isometry.injective (by simpa [hη₀] using hη)
  · exfalso
    have hDist := translationLength_le_displacement η (u.axis t)
    change (η : SL(2, ℝ)) • u.axis t = u.axis s at hη
    rw [hη, u.isometry.dist_eq, Real.dist_eq] at hDist
    have hSpan : |t - s| < u.period := abs_lt.mpr
      ⟨by linarith only [ht.1,hs.2],by linarith only [hs.1,ht.2]⟩
    exact hSpan.not_ge ((hMinimal η hη₀).trans hDist)


/-- The original compact quotient has an actual simple systole with a
length bound that depends only on its original physical area. -/
theorem exists_actual_closed_systole_of_finite_area
    (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hCompact : IsCompact (univ : Set (OrbitSurface Γ))) :
    ∃ u : PrimitiveAxis (DeckGroup Γ) univ,
      u.period < 2 * Real.arcosh (2 + (OrbitSurface.area Γ univ).toReal / (2 * Real.pi)) ∧
      (∀ γ : Γ, γ ≠ 1 → u.period ≤ translationLength γ) ∧
      InjOn (OrbitSurface.projection Γ ∘ u.axis) (Ico 0 u.period) := by
  let a := (OrbitSurface.area Γ univ).toReal
  let x := 2 + a / (2 * Real.pi)
  let r := Real.arcosh x
  have hp : 0 < (2 : ℝ) * Real.pi := by positivity
  have hx : 1 ≤ x := by
    dsimp [x]
    linarith only [div_nonneg (ENNReal.toReal_nonneg : 0 ≤ a) hp.le]
  have hModel : 2 * Real.pi * (Real.cosh r - 1) = a + 2 * Real.pi := by
    rw [Real.cosh_arcosh hx]
    dsimp [x]
    field_simp [Real.pi_ne_zero]
    ring
  have hArea : OrbitSurface.area Γ univ < ENNReal.ofReal (2 * Real.pi * (Real.cosh r - 1)) := by
    calc
      OrbitSurface.area Γ univ = ENNReal.ofReal a := (ENNReal.ofReal_toReal hf).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
        (hModel.symm ▸ lt_add_of_pos_right a hp)
  have hC : IsCompact (ConvexDomain.imageDomain Γ (univ : Set ℍ)) := by
    rw [ConvexDomain.imageDomain_univ]
    exact hCompact
  apply exists_actual_simple_shortest_primitive Γ UpperHalfPlane.I r (Real.arcosh_nonneg hx) hArea
  exact ConvexDomain.nonidentity_abs_trace_gt_two Γ univ UpperHalfPlane.I
    (fun _ _ _ => mem_univ _) ConvexDomain.univGeodesicallyConvex (mem_univ _) hC

end WP.Geometry.HyperbolicModel.ActualSurface
