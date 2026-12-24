import Math.Analysis.CompactRegularArcCharts
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNonlinearChartMotion

/-! Compactly supported motions of regular lifted arcs in the original cut, and their covering lifts. -/

/-! A smooth normal chart with the same original lifted arc and
coordinates, in a prescribed actual upper-half-plane sheet. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

/-- An actual smooth, simple, regular lifted arc has an open smooth
tubular chart in any chosen open sheet containing it. The chart at
normal coordinate zero reads the literal original parameter values. -/
theorem exists_actual_original_arc_normal_chart
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    {a b : ℝ} (hSimple : InjOn q (Icc a b))
    (hReg : ∀ t ∈ Icc a b, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInside : q '' Icc a b ⊆ Ω) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      (e : ℝ × ℝ → ℂ) = originalArcNormalMap (fun t => (q t : ℂ)) ∧
      Icc a b ×ˢ ({0} : Set ℝ) ⊆ e.source ∧
      e.target ⊆ ((↑) : ℍ → ℂ) '' Ω ∧
      (∀ t, e (t, 0) = (q t : ℂ)) ∧
      ContDiff ℝ ∞ (e : ℝ × ℝ → ℂ) ∧
      ∀ z ∈ e.target, ContDiffAt ℝ ∞ e.symm z := by
  let F := originalArcNormalMap (fun t => (q t : ℂ))
  let K := Icc a b ×ˢ ({0} : Set ℝ)
  let V := ((↑) : ℍ → ℂ) '' Ω
  have hF : ContDiff ℝ ∞ F := originalArcNormalMap_contDiff _ hq
  have hZero (t : ℝ) : F (t, 0) = (q t : ℂ) := by simp [F, originalArcNormalMap]
  have hD : ∀ x ∈ K, ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasFDerivAt F (L : (ℝ × ℝ) →L[ℝ] ℂ) x := by
    rintro ⟨t, r⟩ ⟨ht, hr⟩
    have hr₀ : r = 0 := hr
    subst r
    exact originalArcNormalMap_has_invertible_fderiv_at_zero _ hq t (hReg t ht)
  have hInj : InjOn F K := by
    rintro ⟨s, r₁⟩ ⟨hs, hs0⟩ ⟨t, r₂⟩ ⟨ht, ht0⟩ he
    have h₁ : r₁ = 0 := hs0
    have h₂ : r₂ = 0 := ht0
    subst r₁
    subst r₂
    rw [hZero, hZero] at he
    exact Prod.ext (hSimple hs ht (UpperHalfPlane.ext he)) rfl
  have hV : IsOpen V := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap Ω hΩ
  have hKV : F '' K ⊆ V := by
    rintro _ ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
    have hr₀ : r = 0 := hr
    subst r
    rw [hZero]
    exact mem_image_of_mem _ (hInside (mem_image_of_mem q ht))
  obtain ⟨e, he, heSource, heTarget, heInv⟩ :=
    exists_smooth_openPartialHomeomorph_of_compact_embedding (isCompact_Icc.prod isCompact_singleton)
      F hF hInj hD V hV hKV
  refine ⟨e, he, heSource, heTarget, ?_, ?_, heInv⟩
  · intro t
    rw [show e (t, 0) = F (t, 0) from congrFun he _, hZero]
  · rwa [he]

end WP.Spectral.RelativeGeodesic

end

/-! The literal original parameter becomes the horizontal zero section
of a smooth chart in a smaller original upper-half-plane sheet. -/

noncomputable section
set_option autoImplicit false

open Metric Set
open scoped ContDiff UpperHalfPlane

namespace WP.Spectral.RelativeGeodesic

/-- The original compact regular lifted arc has a chart with its
unchanged real parameter and a uniform transverse rectangle. -/
theorem exists_actual_original_zero_normal_section_chart
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) {a b : ℝ}
    (hSimple : InjOn q (Icc a b))
    (hReg : ∀ t ∈ Icc a b, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (V : Set ℍ) (hV : IsOpen V) (hInside : q '' Icc a b ⊆ V) :
    ∃ (Ω : Set ℍ) (χ : OpenPartialHomeomorph ℂ ℂ) (ρ : ℝ),
      0 < ρ ∧ IsOpen Ω ∧ q '' Icc a b ⊆ Ω ∧ Ω ⊆ V ∧
      χ.source = ((↑) : ℍ → ℂ) '' Ω ∧
      (∀ z ∈ χ.source, ContDiffAt ℝ ∞ χ z) ∧ (∀ z ∈ χ.target, ContDiffAt ℝ ∞ χ.symm z) ∧
      (∀ x ∈ Icc a b, χ (q x : ℂ) = (x : ℂ)) ∧
      Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc (-ρ) ρ) ⊆ χ.target := by
  obtain ⟨e, _, hSource, hTarget, hZero, hE, hInv⟩ :=
    exists_actual_original_arc_normal_chart q hq hSimple hReg V hV hInside
  let Ω := ((↑) : ℍ → ℂ) ⁻¹' e.target
  let E := Complex.equivRealProdCLM
  let χ := e.symm.transHomeomorph E.symm.toHomeomorph
  have hΩ : IsOpen Ω := e.open_target.preimage UpperHalfPlane.continuous_coe
  have hC : χ.source = e.target := rfl
  have hχSource : χ.source = ((↑) : ℍ → ℂ) '' Ω := by
    rw [hC]
    apply Subset.antisymm
    · intro z hz
      obtain ⟨x, _, rfl⟩ := hTarget hz
      exact ⟨x, hz, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
  have hΩV : Ω ⊆ V := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hTarget hz
    exact (UpperHalfPlane.ext he) ▸ hw
  have hQ : q '' Icc a b ⊆ Ω := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : (t, (0 : ℝ)) ∈ Icc a b ×ˢ {0} := ⟨ht, mem_singleton 0⟩
    have he := e.map_source (hSource ht0)
    rwa [hZero] at he
  have hMain (x : ℝ) (hx : x ∈ Icc a b) : χ (q x : ℂ) = (x : ℂ) := by
    change E.symm (e.symm (q x : ℂ)) = _
    have hx0 : (x, (0 : ℝ)) ∈ Icc a b ×ˢ {0} := ⟨hx, mem_singleton 0⟩
    rw [← hZero x, e.left_inv (hSource hx0)]
    rfl
  let Z := E.symm '' (Icc a b ×ˢ ({0} : Set ℝ))
  have hZ : IsCompact Z := (isCompact_Icc.prod isCompact_singleton).image E.symm.continuous
  have hZT : Z ⊆ χ.target := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hy0 : y = 0 := hy
    subst y
    have hz : (q x : ℂ) ∈ χ.source := hχSource.symm ▸ mem_image_of_mem _ (hQ (mem_image_of_mem q hx))
    have hm := χ.map_source hz
    rwa [hMain x hx] at hm
  obtain ⟨d, hd, hTube⟩ := hZ.exists_thickening_subset_open χ.open_target hZT
  let ρ := d / 2
  refine ⟨Ω, χ, ρ, half_pos hd, hΩ, hQ, hΩV, hχSource, ?_, ?_, hMain, ?_⟩
  · intro z hz
    exact E.symm.contDiff.contDiffAt.comp z (hInv z hz)
  · intro z _
    exact hE.contDiffAt.comp z E.contDiff.contDiffAt
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hRef : E.symm (x, (0 : ℝ)) ∈ Z := mem_image_of_mem E.symm ⟨hx, mem_singleton 0⟩
    apply hTube (Metric.ball_subset_thickening hRef d ?_)
    have hDelta : E.symm (x, y) - E.symm (x, (0 : ℝ)) = (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [E]
    rw [Metric.mem_ball, dist_eq_norm, hDelta, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs]
    exact (abs_le.mpr hy).trans_lt (half_lt_self hd)

end WP.Spectral.RelativeGeodesic

end

/-! A small smooth displacement in a genuine nonlinear chart is an
actual supported cut motion with the original projected covering lift. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped ContDiff Manifold MatrixGroups NNReal UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- A small smooth displacement in the chosen nonlinear coordinates
can change both coordinates of each original lifted point. Its support
lies in the same genuine projection sheet. -/
theorem exists_actual_cut_smooth_chart_displacement_with_cover
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (χ : OpenPartialHomeomorph ℂ ℂ) (hχSource : χ.source = ((↑) : ℍ → ℂ) '' Ω)
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ ∞ χ z)
    (hχInv : ∀ z ∈ χ.target, ContDiffAt ℝ ∞ χ.symm z)
    (d : ℂ → ℂ) (hd : ContDiff ℝ ∞ d) (c : ℝ≥0) (hc : c < 1) (hLip : LipschitzWith c d)
    (S : Set ℂ) (hS : IsCompact S) (hSTarget : S ⊆ χ.target)
    (hSupport : ∀ z ∉ S, d z = 0)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' Ω)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' Ω → A.map t x = x) ∧
      (∀ (t : unitInterval) z, z ∈ Ω →
        A.coverLift (t, z) = UpperHalfPlane.ofComplex
          (χ.symm (χ (z : ℂ) + Real.smoothTransition t.val • d (χ (z : ℂ))))) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  classical
  have hMotion (t : ℝ) : ∃ F : ℂ ≃ₜ ℂ,
      (∀ z, F z = z + Real.smoothTransition t • d z) ∧
      ContDiff ℝ ∞ (F : ℂ → ℂ) ∧ ContDiff ℝ ∞ (F.symm : ℂ → ℂ) := by
    let σ := Real.smoothTransition t
    have hLipσ : LipschitzWith c (fun z => σ • d z) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact (mul_le_of_le_one_left dist_nonneg (Real.smoothTransition.le_one t)).trans (hLip.dist_le_mul _ _)
    have hSmooth : ContDiff ℝ ∞ (fun z => σ • d z) := by
      exact (show ContDiff ℝ ∞ (fun _ : ℂ => σ) from contDiff_const).smul hd
    exact exists_homeomorph_add_small_smooth_displacement _ c hc hLipσ hSmooth
  choose F hF _ hFInv using hMotion
  have hFZero : F 0 = Homeomorph.refl ℂ := by
    ext z
    rw [hF]
    simp only [Real.smoothTransition.zero, zero_smul, add_zero, Homeomorph.refl_apply, id_eq]
  have hFJoint : ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) := by
    have h : (fun p : ℝ × ℂ => F p.1 p.2) =
        fun p => p.2 + Real.smoothTransition p.1 • d p.2 := funext fun p => hF p.1 p.2
    rw [h]
    exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hd.comp contDiff_snd))
  have hFOut (t : ℝ) (z : ℂ) (hz : z ∉ S) : F t z = z := by
    rw [hF, hSupport z hz, smul_zero, add_zero]
  obtain ⟨A, hFix, hMove, hKeep⟩ := exists_actual_cut_chart_motion_with_cover
    Ω hΩ hInj hInside χ hχSource hχ hχInv F hFZero hFJoint hFInv S hS hSTarget hFOut fixed hFixed
  refine ⟨A, hFix, ?_, hKeep⟩
  intro t z hz
  rw [hMove t z hz, hF]

end WP.Spectral.RelativeGeodesic

end

/-! A small smooth change of the actual original zero normal section
extends to compactly supported ambient motion with the same written
parameter and the original covering lift. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff MatrixGroups NNReal UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- A compactly supported small displacement of the original arc in its
actual chart extends to the ambient cut. The endpoint is the exact
prescribed new lift and all disjoint already positioned lifts stay fixed. -/
theorem exists_actual_cut_small_axis_perturbation
    (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn (OrbitSurface.projection Γ) Ω)
    (hInside : OrbitSurface.projection Γ '' Ω ⊆ interior (imageDomain Γ C))
    (χ : OpenPartialHomeomorph ℂ ℂ) (hχSource : χ.source = ((↑) : ℍ → ℂ) '' Ω)
    (hχ : ∀ z ∈ χ.source, ContDiffAt ℝ ∞ χ z)
    (hχInv : ∀ z ∈ χ.target, ContDiffAt ℝ ∞ χ.symm z)
    {a b : ℝ} (q q' : ℝ → ℍ)
    (hQ : q '' Icc a b ⊆ Ω) (hQ' : q' '' Icc a b ⊆ Ω)
    (hParam : ∀ x ∈ Icc a b, χ (q x : ℂ) = (x : ℂ))
    (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) (K : ℝ≥0) (hLipg : LipschitzWith K g)
    (η : ℝ≥0) (hBound : ∀ x : ℝ, ‖g x‖ ≤ η) (hgOut : ∀ x ∉ Icc a b, g x = 0)
    (hParam' : ∀ x ∈ Icc a b, χ (q' x : ℂ) = (x : ℂ) + g x)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (B : ℝ≥0) (hLipβ : LipschitzWith B β)
    (hβBound : ∀ s : ℝ, |β s| ≤ 1) (hβZero : β 0 = 1) (ρ : ℝ)
    (hβOut : ∀ s ∉ Icc (-ρ) ρ, β s = 0)
    (hRectangle : Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc (-ρ) ρ) ⊆ χ.target)
    (hSmall : K + B * η < 1)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' Ω)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' Ω → A.map t x = x) ∧
      (∀ (t : unitInterval) x, x ∈ Icc a b →
        A.coverLift (t, q x) = UpperHalfPlane.ofComplex
          (χ.symm ((x : ℂ) + Real.smoothTransition t.val • g x))) ∧
      (∀ x ∈ Icc a b, A.coverLift (1, q x) = q' x) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  obtain ⟨d, S, hd, hLip, hCompact, hS, hAxis, hOut⟩ :=
    exists_supported_axis_coordinate_displacement g hg K hLipg η hBound hgOut
      β hβ B hLipβ hβBound hβZero ρ hβOut
  obtain ⟨A, hOutside, hFormula, hKeep⟩ :=
    exists_actual_cut_smooth_chart_displacement_with_cover Ω hΩ hInj hInside
      χ hχSource hχ hχInv d hd (K + B * η) hSmall hLip S hCompact
      (hS.symm ▸ hRectangle) hOut fixed hFixed
  have hMove (t : unitInterval) (x : ℝ) (hx : x ∈ Icc a b) :
      A.coverLift (t, q x) = UpperHalfPlane.ofComplex
        (χ.symm ((x : ℂ) + Real.smoothTransition t.val • g x)) := by
    rw [hFormula t (q x) (hQ (mem_image_of_mem q hx)), hParam x hx, hAxis]
  refine ⟨A, hOutside, hMove, ?_, hKeep⟩
  intro x hx
  have hSource : (q' x : ℂ) ∈ χ.source := hχSource.symm ▸
    mem_image_of_mem ((↑) : ℍ → ℂ) (hQ' (mem_image_of_mem q' hx))
  rw [hMove 1 x hx, show ((1 : unitInterval) : ℝ) = 1 from rfl,
    Real.smoothTransition.one, one_smul, ← hParam' x hx, χ.left_inv hSource, UpperHalfPlane.ofComplex_apply]

end WP.Spectral.RelativeGeodesic

end

/-! Sufficiently small smooth normal-coordinate changes of a compact
arc extend in the original cut with the original covering lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set
open scoped ContDiff MatrixGroups NNReal UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- There is a quantitative small-change radius in the actual normal
chart of the old arc. A smooth coordinate change below this radius
extends through compactly supported ambient maps. Its final lift is
the written new arc and the fixed original lifts stay fixed. -/
theorem exists_actual_compact_support_for_small_arc_perturbations
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) {a b : ℝ}
    (hSimple : InjOn q (Icc a b))
    (hReg : ∀ t ∈ Icc a b, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hQ : q '' Icc a b ⊆ V) :
    ∃ (Ω : Set ℍ) (χ : OpenPartialHomeomorph ℂ ℂ) (δ : ℝ≥0),
      0 < δ ∧ Ω ⊆ V ∧ IsOpen Ω ∧ q '' Icc a b ⊆ Ω ∧
      χ.source = ((↑) : ℍ → ℂ) '' Ω ∧
      (∀ z ∈ χ.source, ContDiffAt ℝ ∞ χ z) ∧ (∀ z ∈ χ.target, ContDiffAt ℝ ∞ χ.symm z) ∧
      (∀ x ∈ Icc a b, χ (q x : ℂ) = (x : ℂ)) ∧
      ∀ (q' : ℝ → ℍ) (_hQ' : q' '' Icc a b ⊆ Ω) (g : ℝ → ℂ) (_ : ContDiff ℝ ∞ g),
        (∀ x : ℝ, ‖g x‖ ≤ δ) → (∀ x : ℝ, ‖deriv g x‖₊ ≤ δ) →
        (∀ x ∉ Icc a b, g x = 0) →
        (∀ x ∈ Icc a b, χ (q' x : ℂ) = (x : ℂ) + g x) →
        ∀ fixed : Set ℍ, Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V) →
          ∃ A : CompactCutIsotopy Γ C,
            (∀ t x, x ∉ OrbitSurface.projection Γ '' Ω → A.map t x = x) ∧
            (∀ (t : unitInterval) x, x ∈ Icc a b →
              A.coverLift (t, q x) = UpperHalfPlane.ofComplex
                (χ.symm ((x : ℂ) + Real.smoothTransition t.val • g x))) ∧
            (∀ x ∈ Icc a b, A.coverLift (1, q x) = q' x) ∧
            ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  obtain ⟨Ω, χ, ρ, hρ, hΩ, hQΩ, hSub, hSource, hSmooth, hInv, hZero, hRect⟩ :=
    exists_actual_original_zero_normal_section_chart q hq hSimple hReg V hV hQ
  obtain ⟨β, B, hβ, hLipβ, hβBound, hβZero, hβOut⟩ := exists_smooth_lipschitz_axis_cutoff hρ
  let δ : ℝ≥0 := (2 * (1 + B))⁻¹
  have hδ : (0 : ℝ≥0) < δ := inv_pos.mpr (by positivity)
  have hSmall : δ + B * δ < 1 := by
    apply NNReal.coe_lt_coe.mp
    push_cast
    change (2 * (1 + (B : ℝ)))⁻¹ + (B : ℝ) * (2 * (1 + (B : ℝ)))⁻¹ < 1
    have hP : 0 < 2 * (1 + (B : ℝ)) := by positivity
    rw [inv_eq_one_div]
    field_simp
    nlinarith [B.coe_nonneg]
  refine ⟨Ω, χ, δ, hδ, hSub, hΩ, hQΩ, hSource, hSmooth, hInv, hZero, ?_⟩
  intro q' hQ' g hg hBound hDeriv hgOut hParam fixed hFixed
  exact exists_actual_cut_small_axis_perturbation Ω hΩ (hInj.mono hSub)
    ((image_mono hSub).trans hInside) χ hSource hSmooth hInv q q' hQΩ hQ' hZero
    g hg δ (lipschitzWith_of_nnnorm_deriv_le (hg.differentiable (by simp)) hDeriv)
    δ hBound hgOut hParam β hβ B hLipβ hβBound hβZero ρ hβOut hRect hSmall fixed
    (hFixed.mono_right (image_mono hSub))

end WP.Spectral.RelativeGeodesic

end

/-! A small C1 change written in literal original upper-half-plane
coordinates can be lifted by a compactly supported original cut motion. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff MatrixGroups NNReal UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- A sufficiently close replacement of a compact original regular
lifted arc is realized by an actual ambient motion, while the specified
other original lifts remain fixed. The tolerance is in the literal
ambient coordinates and the old parameter. -/
theorem exists_actual_compact_cut_motion_of_C1_close_arc
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ))) {a b : ℝ}
    (hSimple : InjOn q (Icc a b))
    (hReg : ∀ t ∈ Icc a b, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hQ : q '' Icc a b ⊆ V)
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    ∃ ε > (0 : ℝ), ∀ (q' : ℝ → ℍ), ContDiff ℝ ∞ (fun t => (q' t : ℂ)) →
      EqOn q' q (Icc a b)ᶜ →
      (∀ x ∈ Icc a b, ‖(q' x : ℂ) - (q x : ℂ)‖ ≤ ε ∧
        ‖deriv (fun t => (q' t : ℂ)) x - deriv (fun t => (q t : ℂ)) x‖ ≤ ε) →
      ∃ A : CompactCutIsotopy Γ C,
        (∀ t x, x ∉ OrbitSurface.projection Γ '' V → A.map t x = x) ∧
        (∀ x ∈ Icc a b, A.coverLift (1, q x) = q' x) ∧
        ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  obtain ⟨Ω, χ, δ, hδ, hΩV, _, hQΩ, hSource, hχ, _, hAxis, hMotion⟩ :=
    exists_actual_compact_support_for_small_arc_perturbations V hV hInj hInside q hq hSimple hReg hQ
  have hQχ : (fun t => (q t : ℂ)) '' Icc a b ⊆ χ.source := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hSource]
    exact mem_image_of_mem _ (hQΩ (mem_image_of_mem q hx))
  obtain ⟨ε, hε, hChart⟩ := exists_small_chart_error_of_C1_close χ
    (fun t => (q t : ℂ)) hq χ.source χ.open_source hχ hQχ (NNReal.coe_pos.mpr hδ)
  refine ⟨ε, hε, fun q' hq' hEq hNear => ?_⟩
  have hEq' : EqOn (fun t => (q' t : ℂ)) (fun t => (q t : ℂ)) (Icc a b)ᶜ :=
    fun x hx => congrArg ((↑) : ℍ → ℂ) (hEq hx)
  obtain ⟨hQ', hg, hG⟩ := hChart (fun t => (q' t : ℂ)) hq' hEq' hNear
  let g (x : ℝ) := χ (q' x : ℂ) - χ (q x : ℂ)
  have hQ'Ω : q' '' Icc a b ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    have h := hQ' (mem_image_of_mem (fun t => (q' t : ℂ)) hx)
    rw [hSource] at h
    obtain ⟨z, hz, he⟩ := h
    exact (UpperHalfPlane.ext he) ▸ hz
  have hShape (x : ℝ) (hx : x ∈ Icc a b) : χ (q' x : ℂ) = (x : ℂ) + g x := by
    dsimp only [g]
    rw [hAxis x hx, add_sub_cancel]
  obtain ⟨A, hOutside, _, hFinal, hKeep⟩ := hMotion q' hQ'Ω g hg
    (fun x => (hG x).1) (fun x => NNReal.coe_le_coe.mp (hG x).2)
    (fun x hx => sub_eq_zero.mpr (congrArg χ (hEq' hx))) hShape fixed hFixed
  exact ⟨A, fun t x hx => hOutside t x (fun h => hx (image_mono hΩV h)), hFinal, hKeep⟩

end WP.Spectral.RelativeGeodesic

end

/-! Reverse a compact cut motion at its actual endpoint, and retain the
literal reversed path of its original covering lift. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped ContDiff MatrixGroups Manifold UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

private theorem homeomorph_inverse_fixes {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ X) {x : X} (h : e x = x) : e.symm x = x := by
  apply e.injective
  rw [e.apply_symm_apply, h]

/-- Use the original time path backwards, starting at its final map. -/
def CompactCutIsotopy.reversedAtEndpoint (A : CompactCutIsotopy Γ C) :
    CompactCutIsotopy Γ C where
  map t := (A.map 1).symm.trans (A.map (1 - t))
  start := by
    ext x
    change A.map (1 - 0) ((A.map 1).symm x) = x
    rw [sub_zero, Homeomorph.apply_symm_apply]
  smooth := by
    exact A.smooth.comp
      ((contMDiff_const.sub contMDiff_fst).prodMk ((A.smooth_inverse 1).comp contMDiff_snd))
  smooth_inverse t := (A.smooth.comp (contMDiff_const.prodMk contMDiff_id)).comp (A.smooth_inverse (1 - t))
  supported := by
    obtain ⟨K, hKc, hK, hFixed⟩ := A.supported
    refine ⟨K, hKc, hK, fun t x hx => ?_⟩
    change A.map (1 - t) ((A.map 1).symm x) = x
    rw [homeomorph_inverse_fixes _ (hFixed 1 x hx), hFixed (1 - t) x hx]

/-- Any set fixed along the whole original motion is fixed along its reversal. -/
theorem CompactCutIsotopy.reversedAtEndpoint_fixed (A : CompactCutIsotopy Γ C)
    {z : OrbitSurface Γ} (h : ∀ t, A.map t z = z) :
    ∀ t, A.reversedAtEndpoint.map t z = z := by
  intro t
  change A.map (1 - t) ((A.map 1).symm z) = z
  rw [homeomorph_inverse_fixes _ (h 1), h]

/-- The reverse motion starts at the actual final lift, so it reverses
the path itself in the original cover. -/
theorem CompactCutIsotopy.coverLift_reversedAtEndpoint (A : CompactCutIsotopy Γ C)
    (z : ℍ) (t : unitInterval) :
    A.reversedAtEndpoint.coverLift (t, A.coverLift (1, z)) =
      A.coverLift (unitInterval.symm t, z) := by
  let B := A.reversedAtEndpoint
  let w := A.coverLift (1, z)
  let L₁ (s : unitInterval) := B.coverLift (s, w)
  let L₂ (s : unitInterval) := A.coverLift (unitInterval.symm s, z)
  have h₁ : Continuous L₁ := B.coverLift.continuous.comp (continuous_id.prodMk continuous_const)
  have h₂ : Continuous L₂ := A.coverLift.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)
  have hProj : OrbitSurface.projection Γ ∘ L₁ = OrbitSurface.projection Γ ∘ L₂ := by
    funext s
    change OrbitSurface.projection Γ (B.coverLift (s, w)) =
      OrbitSurface.projection Γ (A.coverLift (unitInterval.symm s, z))
    rw [B.coverLift_projected s w, A.coverLift_projected (unitInterval.symm s) z, unitInterval.coe_symm_eq]
    change A.map (1 - s.val) ((A.map 1).symm (OrbitSurface.projection Γ (A.coverLift (1, z)))) =
      A.map (1 - s.val) (OrbitSurface.projection Γ z)
    rw [A.coverLift_projected, show ((1 : unitInterval) : ℝ) = 1 from rfl, Homeomorph.symm_apply_apply]
  have hZero : L₁ 0 = L₂ 0 := by
    change B.coverLift (0, w) = A.coverLift (unitInterval.symm 0, z)
    rw [B.coverLift_zero, unitInterval.symm_zero]
  exact congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq h₁ h₂ hProj 0 hZero) t

end WP.Spectral.RelativeGeodesic

end

/-! A compact family of original regular embedded arcs in one original
projection sheet is realized at its endpoint by finitely many supported
motions, with the given covering lifts and parameters. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Metric Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- A compact path of original regular embedded arcs yields an actual
compact cut motion between its endpoints. The family is relative to the
old parameter outside the time interval, and the given old fixed lifts
stay fixed for the whole motion. -/
theorem exists_actual_cut_motion_of_regular_arc_family
    (V : Set ℍ) (hV : IsOpen V) (hInj : InjOn (OrbitSurface.projection Γ) V)
    (hInside : OrbitSurface.projection Γ '' V ⊆ interior (imageDomain Γ C))
    {a b : ℝ} (q : unitInterval → ℝ → ℍ)
    (hq : ∀ s, ContDiff ℝ ∞ (fun x => (q s x : ℂ)))
    (hSimple : ∀ s, InjOn (q s) (Icc a b))
    (hReg : ∀ s, ∀ x ∈ Icc a b, deriv (fun y => (q s y : ℂ)) x ≠ 0)
    (hQ : ∀ s, q s '' Icc a b ⊆ V)
    (hSame : ∀ s, EqOn (q s) (q 0) (Icc a b)ᶜ)
    (hValue : Continuous (fun p : unitInterval × Icc a b => (q p.1 p.2 : ℂ)))
    (hDeriv : Continuous (fun p : unitInterval × Icc a b => deriv (fun x => (q p.1 x : ℂ)) p.2))
    (fixed : Set ℍ) (hFixed : Disjoint (OrbitSurface.projection Γ '' fixed) (OrbitSurface.projection Γ '' V)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' V → A.map t x = x) ∧
      (∀ x ∈ Icc a b, A.coverLift (1, q 0 x) = q 1 x) ∧
      ∀ (t : unitInterval) z, z ∈ fixed → A.coverLift (t, z) = z := by
  classical
  let Rel (s t : unitInterval) :=
    ∃ A : CompactCutIsotopy Γ C,
      (∀ u x, x ∉ OrbitSurface.projection Γ '' V → A.map u x = x) ∧
      ∀ x ∈ Icc a b, A.coverLift (1, q s x) = q t x
  have hId (s : unitInterval) : Rel s s := by
    let I : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
    exact ⟨I, fun _ _ _ => rfl, fun x _ =>
      I.coverLift_eq_self_of_projected_fixed (q s x) (fun _ => rfl) 1⟩
  have hTrans {s t v : unitInterval} (ht : Rel s t) (hv : Rel t v) : Rel s v := by
    obtain ⟨A, hA, hEndA⟩ := ht
    obtain ⟨B, hB, hEndB⟩ := hv
    refine ⟨A.followedBy B, ?_, ?_⟩
    · intro u x hx
      change B.map u (A.map u x) = x
      rw [hA u x hx, hB u x hx]
    · intro x hx
      rw [A.coverLift_followedBy, hEndA x hx, hEndB x hx]
  have hSymm {s t : unitInterval} (h : Rel s t) : Rel t s := by
    obtain ⟨A, hA, hEnd⟩ := h
    refine ⟨A.reversedAtEndpoint, fun u x hx => A.reversedAtEndpoint_fixed (fun v => hA v x hx) u, ?_⟩
    intro x hx
    rw [← hEnd x hx, A.coverLift_reversedAtEndpoint, unitInterval.symm_one, A.coverLift_zero]
  have hNear (s : unitInterval) : ∃ δ > (0 : ℝ), ball s δ ⊆ {t | Rel s t} := by
    obtain ⟨ε, hε, hMove⟩ := exists_actual_compact_cut_motion_of_C1_close_arc
      V hV hInj hInside (q s) (hq s) (hSimple s) (hReg s) (hQ s) fixed hFixed
    obtain ⟨δv, hδv, hUV⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hValue) ε hε
    obtain ⟨δd, hδd, hUD⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hDeriv) ε hε
    refine ⟨min δv δd, lt_min hδv hδd, fun t ht => ?_⟩
    have hNear' : ∀ x ∈ Icc a b, ‖(q t x : ℂ) - (q s x : ℂ)‖ ≤ ε ∧
        ‖deriv (fun y => (q t y : ℂ)) x - deriv (fun y => (q s y : ℂ)) x‖ ≤ ε := by
      intro x hx
      let y : Icc a b := ⟨x, hx⟩
      have hPair : dist (t, y) (s, y) = dist t s := by
        simp [Prod.dist_eq]
      have hv' : dist (t, y) (s, y) < δv := hPair.trans_lt
        ((mem_ball.mp ht).trans_le (min_le_left _ _))
      have hd' : dist (t, y) (s, y) < δd := hPair.trans_lt
        ((mem_ball.mp ht).trans_le (min_le_right _ _))
      have hv := hUV hv'
      have hd := hUD hd'
      exact ⟨by simpa only [dist_eq_norm] using hv.le, by simpa only [dist_eq_norm] using hd.le⟩
    have hRel : EqOn (q t) (q s) (Icc a b)ᶜ := fun x hx => (hSame t hx).trans (hSame s hx).symm
    obtain ⟨A, hA, hEnd, _⟩ := hMove (q t) (hq t) hRel hNear'
    exact ⟨A, hA, hEnd⟩
  let Reachable : Set unitInterval := {s | Rel 0 s}
  have hOpen : IsOpen Reachable := Metric.isOpen_iff.mpr fun s hs => by
    obtain ⟨δ, hδ, hRel⟩ := hNear s
    exact ⟨δ, hδ, fun t ht => hTrans hs (hRel ht)⟩
  have hOpenCompl : IsOpen Reachableᶜ := Metric.isOpen_iff.mpr fun s hs => by
    obtain ⟨δ, hδ, hRel⟩ := hNear s
    exact ⟨δ, hδ, fun t ht h => hs (hTrans h (hSymm (hRel ht)))⟩
  have hClosed : IsClosed Reachable := by simpa only [compl_compl] using hOpenCompl.isClosed_compl
  have hReach : Reachable = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨0, hId 0⟩
  have hOne : (1 : unitInterval) ∈ Reachable := hReach.symm ▸ mem_univ _
  obtain ⟨A, hA, hEnd⟩ := hOne
  refine ⟨A, hA, hEnd, fun t z hz => A.coverLift_eq_self_of_projected_fixed z (fun u => ?_) t⟩
  exact hA u.val _ (disjoint_left.mp hFixed (mem_image_of_mem _ hz))

end WP.Spectral.RelativeGeodesic

end
