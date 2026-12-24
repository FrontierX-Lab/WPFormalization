import Papers.WP.Proof.Spectral.Cusps.ShortPantsOddRayleigh
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGlobalDoubleH1
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNeumannLimit
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLimit
import Papers.WP.Proof.Spectral.ActualFilledL2Transfer.NormLimit

/-! The original centered Neumann representative gives a mean-zero
even trial on the same complete two-copy quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.RelativeGeodesic WP.V5.Spectral.FilledL2Transfer

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "A" => canonicalArea Γ C
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "fold" => finiteCutEvenRetraction Δ hf F hs hd z hz

/-- Center and evenly extend the original finite cut Neumann function,
using its true original average and total doubled area. -/
theorem actual_short_pants_centered_even_trial
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty)
    (hχ : finiteCutBettiEuler Δ hf F hs hd z hz = -1)
    (i : BoundaryWall (pieceDomain Δ F z))
    (u : Space Γ C → ℂ) (hu : MemLp u 2 A)
    (hE : neumannFormEnergy Γ C hI (hu.toLp u) < ⊤) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    letI : Nonempty B := hB.to_subtype
    let σ := wallEvenSwap Γ C z ho hi hc hconv hgeo i
    ∃ (w : OrbitSurface E → ℂ) (hw : MemLp w 2 (OrbitSurface.area E)),
      (∀ q, w (σ q) = w q) ∧
      (∫ q, w q ∂OrbitSurface.area E) = 0 ∧
      ENNReal.ofReal (‖hw.toLp w‖ ^ 2) = 2 * quotientCenteredSquareMass Γ C u (⨍ p,u p ∂A) ∧
      weakEnergy E w ≤ 2 * neumannFormEnergy Γ C hI (hu.toLp u) ∧
      ∃ gx gy, IsWeakGradient E w gx gy := by
  classical
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  let : Nonempty B := hB.to_subtype
  have hA : A univ ≠ ⊤ := by
    have h := finiteCut_area_betti_euler Δ hf F hs hd z hz
    rw [hχ] at h
    change A univ = _ at h
    exact h.trans_ne ENNReal.ofReal_ne_top
  let : IsFiniteMeasure A := ⟨lt_top_iff_ne_top.mpr hA⟩
  let m : ℂ := ⨍ p,u p ∂A
  let v : Space Γ C → ℂ := fun p => u p - m
  let F₀ : OrbitSurface E → Space Γ C := fold
  let w : OrbitSurface E → ℂ := v ∘ F₀
  have hMain := neumannFormEnergy_eq_domainWeakEnergy Γ C hI hi hc u hu
  have hOld : ∃ gx gy, WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy := by
    by_contra hNone
    have hTop : domainWeakEnergy Γ C hI u = ⊤ :=
      top_unique (le_iInf fun gx => le_iInf fun gy => le_iInf fun hg => (hNone ⟨gx,gy,hg⟩).elim)
    rw [hMain,hTop] at hE
    exact (lt_irrefl _ hE)
  obtain ⟨a,b,hab⟩ := hOld
  have hPhysical : neumannFormEnergy Γ C hI (hu.toLp u) = domainGradientEnergy Γ C a b :=
    hMain.trans (domainWeakEnergy_eq_gradientEnergy Γ C hI hc hgeo hab)
  have hv : MemLp v 2 A := hu.sub (memLp_const m)
  have hg : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI v) a b := by
    have hP := planeInterior_isOpen C
    have hg := actual_weakGradientOn_sub hP hab (domain_constant_weak_gradient Γ C hI m)
    change WeakGradientOn (planeInterior C)
      (domainPlaneLift Γ C hI u - domainPlaneLift Γ C hI (fun _ => m)) (a - 0) (b - 0) at hg
    simp only [sub_zero] at hg
    apply weakGradientOn_congr_function hP.measurableSet ?_ hg
    intro p hp
    obtain ⟨hpos,_⟩ := hp
    simp only [domainPlaneLift,dite_eq_left hpos,Pi.sub_apply,v]
  obtain ⟨hw,gx,gy,hgw,hGbound,_⟩ := finiteCutEvenExtension_h1 Δ hf F hs hd z hz v hv
    a b hg (hPhysical ▸ hE)
  let σ := wallEvenSwap Γ C z ho hi hc hconv hgeo i
  have hEven (q : OrbitSurface E) : w (σ q) = w q := by
    obtain ⟨hL,hR⟩ := wallEvenSwap_sides Γ C z ho hi hc hconv hgeo i
    have hC : q ∈ range (wallLeftMap Γ C z ho) ∪ range (wallRightMap Γ C z ho i) := by
      rw [wallMaps_whole_cover Γ C z ho hi hc hconv hgeo i]
      trivial
    have hSection (p : Space Γ C) : fold (wallLeftMap Γ C z ho p) = p :=
      finiteCutEvenRetraction_section Δ hf F hs hd z hz p
    rcases hC with ⟨p,rfl⟩ | ⟨p,rfl⟩
    · change v (fold (σ _)) = v (fold _)
      rw [hL, hSection, finiteCutEvenRetraction_right Δ hf F hs hd z hz i]
    · change v (fold (σ _)) = v (fold _)
      rw [hR,hSection, finiteCutEvenRetraction_right Δ hf F hs hd z hz i]
  let μ := OrbitSurface.area E
  have hFold : Measurable F₀ :=
    (finiteCutEvenRetraction_lipschitz Δ hf F hs hd z hz).continuous.measurable
  have hMap : Measure.map F₀ μ = A + A := by
    have h := finiteCutEvenRetraction_map_area Δ hf F hs hd z hz
    rw [ite_eq_left hB] at h
    exact h
  have hVi := hv.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hV0 : (∫ q, v q ∂A) = 0 := integral_sub_average A u
  have hW0 : (∫ q, w q ∂μ) = 0 := by
    have hInt : Integrable v (Measure.map F₀ μ) := hMap.symm ▸ hVi.add_measure hVi
    change (∫ q, v (F₀ q) ∂μ) = 0
    rw [← integral_map hFold.aemeasurable hInt.aestronglyMeasurable,
      hMap, integral_add_measure hVi hVi, hV0, add_zero]
  have hMass : ENNReal.ofReal (‖hw.toLp w‖ ^ 2) =
      2 * quotientCenteredSquareMass Γ C u (⨍ p,u p ∂A) := by
    let f : Space Γ C → ℝ≥0∞ := fun p => ENNReal.ofReal (‖v p‖ ^ 2)
    have hm : AEMeasurable f A := by
      have hvM := hv.aemeasurable
      dsimp only [f]
      fun_prop
    have hm' : AEMeasurable f (Measure.map F₀ μ) := hMap.symm ▸ hm.add_measure hm
    rw [← raw_mass_eq_ofReal_toLp_norm_sq μ w hw]
    change (∫⁻ q, f (F₀ q) ∂μ) = _
    rw [← lintegral_map' hm' hFold.aemeasurable, hMap, lintegral_add_measure, two_mul]
    rfl
  have hWeak : weakEnergy E w ≤ 2 * neumannFormEnergy Γ C hI (hu.toLp u) := by
    rw [weakEnergy_eq_gradientEnergy E hgw, hPhysical]
    exact hGbound
  exact ⟨w,hw,hEven,hW0,hMass,hWeak,gx,gy,hgw⟩

end WP.V5.Spectral.ShortPantsResidual
