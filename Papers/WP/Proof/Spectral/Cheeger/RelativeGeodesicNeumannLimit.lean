import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaL2Limit
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaFiniteCutoff
import Papers.WP.Proof.Geometry.ActualTrimmedPoincare.ActualTrimmedPoincare

/-! The cusp cutoff limit in the original Neumann form and variance.
The finite cut and its canonical measure are fixed throughout. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter MeasureTheory Set
open scoped ENNReal _root_.Topology UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut

private def weightedWeakCoordinate (g : Plane → ℂ) (p : ℍ) : ℂ :=
  (p.im : ℂ) * g (p.re, p.im)

section ActualDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)

local notation "μ" => volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)

private theorem domainGradientEnergy_eq_weighted_masses (gx gy : Plane → ℂ)
    (hx : MemLp (weightedWeakCoordinate gx) 2 μ) :
    domainGradientEnergy Γ C gx gy =
      (∫⁻ p, ENNReal.ofReal (‖weightedWeakCoordinate gx p‖ ^ 2) ∂μ) +
        ∫⁻ p, ENNReal.ofReal (‖weightedWeakCoordinate gy p‖ ^ 2) ∂μ := by
  unfold domainGradientEnergy
  rw [← lintegral_add_left' (hx.aemeasurable.norm.pow_const 2).ennreal_ofReal]
  apply lintegral_congr
  intro p
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  congr 1
  simp only [weightedWeakCoordinate, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos p.im_pos, mul_pow, mul_add]

/-- The literal hyperbolic energy converges under strong convergence of
the actual weighted weak gradient. -/
private theorem domainGradientEnergy_tendsto_of_square_error
    {gx gy : Plane → ℂ} {Gx Gy : ℕ → Plane → ℂ}
    (hx : MemLp (weightedWeakCoordinate gx) 2 μ) (hy : MemLp (weightedWeakCoordinate gy) 2 μ)
    (hX : ∀ n, MemLp (weightedWeakCoordinate (Gx n)) 2 μ)
    (hY : ∀ n, MemLp (weightedWeakCoordinate (Gy n)) 2 μ)
    (h : Tendsto (fun n => domainGradientEnergy Γ C (Gx n - gx) (Gy n - gy)) atTop (𝓝 0)) :
    Tendsto (fun n => domainGradientEnergy Γ C (Gx n) (Gy n)) atTop
      (𝓝 (domainGradientEnergy Γ C gx gy)) := by
  have hsub (a b : Plane → ℂ) :
      weightedWeakCoordinate (a - b) = weightedWeakCoordinate a - weightedWeakCoordinate b := by
    funext p
    simp only [weightedWeakCoordinate, Pi.sub_apply, mul_sub]
  have hsplit n := domainGradientEnergy_eq_weighted_masses Γ C (Gx n - gx) (Gy n - gy)
    (by rw [hsub]; exact (hX n).sub hx)
  simp_rw [hsplit, hsub, Pi.sub_apply] at h
  have hXlim : Tendsto (fun n => ∫⁻ p, ENNReal.ofReal
      (‖weightedWeakCoordinate (Gx n) p - weightedWeakCoordinate gx p‖ ^ 2) ∂μ) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze h (fun _ => bot_le) (fun _ => le_self_add)
  have hYlim : Tendsto (fun n => ∫⁻ p, ENNReal.ofReal
      (‖weightedWeakCoordinate (Gy n) p - weightedWeakCoordinate gy p‖ ^ 2) ∂μ) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze h (fun _ => bot_le) (fun _ => le_add_self)
  simp_rw [domainGradientEnergy_eq_weighted_masses Γ C _ _ (hX _),
    domainGradientEnergy_eq_weighted_masses Γ C _ _ hx]
  exact (l2_square_mass_tendsto μ hx hX hXlim).add (l2_square_mass_tendsto μ hy hY hYlim)

variable (hI : (interior C).Nonempty)

private theorem neumannFormEnergy_eq_of_actual_weak_gradient (hInv : Invariant Γ C)
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C) {f : Space Γ C → ℂ}
    (hf : MemLp f 2 (canonicalArea Γ C)) {gx gy : Plane → ℂ}
    (hg : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy) :
    neumannFormEnergy Γ C hI (hf.toLp f) = domainGradientEnergy Γ C gx gy :=
  (neumannFormEnergy_eq_domainWeakEnergy Γ C hI hInv hc f hf).trans
    (domainWeakEnergy_eq_gradientEnergy Γ C hI hc hgeo hg)

private theorem exists_finite_neumann_gradient (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) {f : Space Γ C → ℂ} (hf : MemLp f 2 (canonicalArea Γ C))
    (henergy : neumannFormEnergy Γ C hI (hf.toLp f) ≠ ⊤) :
    ∃ gx gy : Plane → ℂ, WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy ∧
      domainGradientEnergy Γ C gx gy ≠ ⊤ := by
  have hw : ∃ gx gy : Plane → ℂ,
      WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy := by
    by_contra h
    apply henergy
    rw [neumannFormEnergy_eq_domainWeakEnergy Γ C hI hInv hc f hf]
    apply top_unique
    exact le_iInf fun gx => le_iInf fun gy => le_iInf fun hg => (h ⟨gx, gy, hg⟩).elim
  obtain ⟨gx, gy, hg⟩ := hw
  exact ⟨gx, gy, hg,
    (neumannFormEnergy_eq_of_actual_weak_gradient Γ C hI hInv hc hgeo hf hg) ▸ henergy⟩

end ActualDomain

section FiniteCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "A" => canonicalArea Γ C
local notation "V" => fun u : Space Γ C → ℂ => quotientCenteredSquareMass Γ C u (⨍ x, u x ∂A)

include hf hs hd

/-- Compactly supported truncations converge in the original Neumann
form energy and variance. Positive variance also gives convergence of the
original Neumann Rayleigh quotient. -/
theorem actual_finiteCut_neumann_variance_energy_cutoff_limits
    {f : Space Γ C → ℂ} (hfL2 : MemLp f 2 A)
    (hfinite : neumannFormEnergy Γ C hI (hfL2.toLp f) ≠ ⊤) :
    ∃ (U : ℕ → Space Γ C → ℂ) (hU : ∀ n, MemLp (U n) 2 A),
      (∀ n, HasCompactSupport (U n) ∧ neumannFormEnergy Γ C hI ((hU n).toLp (U n)) ≠ ⊤) ∧
      Tendsto (fun n => V (U n)) atTop (𝓝 (V f)) ∧
      Tendsto (fun n => neumannFormEnergy Γ C hI ((hU n).toLp (U n))) atTop
        (𝓝 (neumannFormEnergy Γ C hI (hfL2.toLp f))) ∧
      (V f ≠ 0 → (∀ᶠ n in atTop, 0 < V (U n)) ∧
        Tendsto (fun n => neumannFormEnergy Γ C hI ((hU n).toLp (U n)) / V (U n))
          atTop (𝓝 (neumannFormEnergy Γ C hI (hfL2.toLp f) / V f))) := by
  have hInv := pieceDomain_invariant Δ F z
  have hc := pieceDomain_closed Δ F z
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  have hA : A univ ≠ ⊤ := by
    rw [canonicalArea_univ Γ C hInv hc]
    exact pieceDomain_finite_area Δ hf F z hz
  let : IsFiniteMeasure A := ⟨lt_top_iff_ne_top.mpr hA⟩
  obtain ⟨gx, gy, hg, hgfin⟩ := exists_finite_neumann_gradient Γ C hI hInv hc hgeo hfL2 hfinite
  obtain ⟨U, Gx, Gy, hWs, hUmass, hGerr⟩ :=
    actual_finiteCut_neumann_compact_cutoff_approximation Δ hf F hs hd z hz hfL2 hg hgfin
  let hU n := (hWs n).2.1
  have hV : Tendsto (fun n => V (U n)) atTop (𝓝 (V f)) :=
    l2_centered_square_mass_tendsto A hfL2 hU hUmass
  obtain ⟨hx, hy⟩ := domain_weak_gradient_coordinates_memLp Γ C hI hc hgeo hg hgfin
  have hG n := domain_weak_gradient_coordinates_memLp Γ C hI hc hgeo (hWs n).2.2.1 (hWs n).2.2.2
  have hE : Tendsto (fun n => neumannFormEnergy Γ C hI ((hU n).toLp (U n))) atTop
      (𝓝 (neumannFormEnergy Γ C hI (hfL2.toLp f))) := by
    simp_rw [neumannFormEnergy_eq_of_actual_weak_gradient Γ C hI hInv hc hgeo (hU _) (hWs _).2.2.1,
      neumannFormEnergy_eq_of_actual_weak_gradient Γ C hI hInv hc hgeo hfL2 hg]
    exact domainGradientEnergy_tendsto_of_square_error Γ C hx hy
      (fun n => (hG n).1) (fun n => (hG n).2) hGerr
  refine ⟨U, hU, fun n => ⟨(hWs n).1, ?_⟩, hV, hE, fun hv => ⟨?_, ?_⟩⟩
  · rw [neumannFormEnergy_eq_of_actual_weak_gradient Γ C hI hInv hc hgeo (hU n) (hWs n).2.2.1]
    exact (hWs n).2.2.2
  · exact hV.eventually (lt_mem_nhds (pos_iff_ne_zero.mpr hv))
  · exact ENNReal.Tendsto.div hE (Or.inr hv) hV (Or.inr hfinite)

/-- A Poincaré bound on compactly supported functions on the original finite
cut extends with the same constant to its full original Neumann form. -/
theorem original_finiteCut_neumann_variance_gap_iff_compact (gamma : ℝ) :
    originalNeumannVarianceGap Γ C hI gamma ↔
      ∀ (f : Space Γ C → ℂ), HasCompactSupport f → ∀ (hfL2 : MemLp f 2 A),
        ENNReal.ofReal gamma * V f ≤ neumannFormEnergy Γ C hI (hfL2.toLp f) := by
  constructor
  · intro h f _ hfL2
    exact h f hfL2
  · intro h f hfL2
    by_cases he : neumannFormEnergy Γ C hI (hfL2.toLp f) = ⊤
    · rw [he]
      exact le_top
    · obtain ⟨U, hU, hcomp, hV, hE, _⟩ :=
        actual_finiteCut_neumann_variance_energy_cutoff_limits Δ hf F hs hd z hz hfL2 he
      exact le_of_tendsto_of_tendsto' (ENNReal.Tendsto.const_mul hV
        (Or.inr ENNReal.ofReal_ne_top)) hE (fun n => h (U n) (hcomp n).1 (hU n))

/-- Weak-gradient estimates on compactly supported finite-energy tests suffice
for the precise original Neumann gap used by the trimmed-piece arguments. -/
theorem original_finiteCut_neumann_variance_gap_of_compact_weak (gamma : ℝ)
    (hcompact : ∀ (f : Space Γ C → ℂ), HasCompactSupport f → MemLp f 2 A →
      ∀ gx gy : Plane → ℂ, WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI f) gx gy →
        domainGradientEnergy Γ C gx gy ≠ ⊤ →
        ENNReal.ofReal gamma * V f ≤ domainGradientEnergy Γ C gx gy) :
    originalNeumannVarianceGap Γ C hI gamma := by
  refine (original_finiteCut_neumann_variance_gap_iff_compact Δ hf F hs hd z hz gamma).mpr ?_
  intro f hcompactf hfL2
  by_cases he : neumannFormEnergy Γ C hI (hfL2.toLp f) = ⊤
  · rw [he]
    exact le_top
  · have hInv := pieceDomain_invariant Δ F z
    have hc := pieceDomain_closed Δ F z
    have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
    obtain ⟨gx, gy, hg, hE⟩ := exists_finite_neumann_gradient Γ C hI hInv hc hgeo hfL2 he
    rw [neumannFormEnergy_eq_of_actual_weak_gradient Γ C hI hInv hc hgeo hfL2 hg]
    exact hcompact f hcompactf hfL2 gx gy hg hE

end FiniteCut

end WP.Spectral.RelativeGeodesic
