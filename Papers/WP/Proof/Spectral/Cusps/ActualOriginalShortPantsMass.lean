import Papers.WP.Proof.Spectral.Cusps.ActualShortPantsNeumannGap
import Papers.WP.Proof.Spectral.Cusps.ActualDisjointPantsCuspMass
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Seam

/-! The original sole pants waist supplies the required double seam,
and closes the centered gap and both cusp mass estimates on actual cuts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.RegularizedHeat WP.V5.DenseSpectral

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

section OnePiece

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

/-- Formula (14.14), with the genuine sole short waist of the original
pants component, and no extra analytic premise in its weak Neumann domain. -/
theorem actual_original_short_pants_neumann_gap
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty)
    (hχ : finiteCutBettiEuler Δ hf F hs hd z hz = -1)
    (p : ParabolicCuspClass Γ) (q : Classes.Primitive Γ)
    (hWaist : domainClassTrace Γ C q = B) (hLen : Classes.length Γ q ≤ 1 / 48)
    (u : Space Γ C → ℂ) (hu : MemLp u 2 A) :
    quotientCenteredSquareMass Γ C u (⨍ x,u x ∂A) ≤
      4 * neumannFormEnergy Γ C hI (hu.toLp u) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  let c := promotePrimitiveClass Γ C hi hc hconv hgeo z ho q
  have hcLen : Classes.length E c ≤ 1/48 := by
    change Classes.length (wallEvenSL Γ C z ho)
      (promotePrimitiveClass Γ C hi hc hconv hgeo z ho q) ≤ _
    rwa [promotePrimitiveClass_length]
  have hSeam : finiteCutEvenIncludePoint Δ hf F hs hd z hz '' B = Classes.trace E c := by
    change wallLeftMap Γ C z ho '' B =
      Classes.trace (wallEvenSL Γ C z ho) (promotePrimitiveClass Γ C hi hc hconv hgeo z ho q)
    rw [promoted_trace_eq,hWaist]
  exact actual_short_pants_neumann_gap Δ hf F hs hd z hz hB hχ p c hSeam hcLen u hu

/-- Formula (14.15), using the actual Neumann gap on the original
pants and its actual quarter-area cusp. -/
theorem actual_original_short_pants_anchored_mass_le
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty)
    (hχ : finiteCutBettiEuler Δ hf F hs hd z hz = -1)
    (hShort : ∀ q ∈ F, Classes.length Δ q < 1 / 2)
    (p : ParabolicCuspClass Γ) (q : Classes.Primitive Γ)
    (hWaist : domainClassTrace Γ C q = B) (hLen : Classes.length Γ q ≤ 1 / 48)
    (u : Space Γ C → ℂ) (hu : MemLp u 2 A)
    (hE : neumannFormEnergy Γ C hI (hu.toLp u) ≠ ⊤)
    (hZero : (∫ x in Subtype.val ⁻¹' cuspClassRegionAt Γ (Real.arsinh (1 / 8)) p, u x ∂A) = 0) :
    (∫ x, ‖u x‖ ^ 2 ∂A) ≤ 4 * (1 + 8 * Real.pi) *
      (neumannFormEnergy Γ C hI (hu.toLp u)).toReal :=
  actual_finiteCut_pants_cusp_mass_le_neumannEnergy Δ hf F hs hd z hz hχ hShort p u hu hE hZero
    (actual_original_short_pants_neumann_gap Δ hf F hs hd z hz hB hχ p q hWaist hLen u hu)

end OnePiece

variable {ι : Type*} [Finite ι] (z : ι → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ F)
local notation "Γ[" i "]" => pieceGroup Δ F (z i)
local notation "C[" i "]" => pieceDomain Δ F (z i)
local notation "U[" i "]" => ambientComponentImage Δ F (z i)

/-- Formula (14.16) on the original disjoint pants union. The centered
Neumann comparison is proved on these same pieces from their genuine
sole short waists. -/
theorem actual_original_disjoint_short_pants_cuspidal_mass_le
    (hShort : ∀ q ∈ F, Classes.length Δ q < 1 / 2)
    (hB : ∀ i, (boundary Γ[i] C[i]).Nonempty)
    (hχ : ∀ i, finiteCutBettiEuler Δ hf F hs hd (z i) (hz i) = -1)
    (hDisj : Pairwise (Disjoint on fun i => U[i]))
    (D : Cusps.CuspAtlas Δ) (j : ι → Fin D.count) (c : ∀ i, ParabolicCuspClass Γ[i])
    (hj : ∀ i, CuspAtlasCount.cuspClass Δ D (j i) = finiteCutCuspClassMap Δ F (z i) (hz i) (c i))
    (q : ∀ i, Classes.Primitive Γ[i])
    (hWaist : ∀ i, domainClassTrace Γ[i] C[i] (q i) = boundary Γ[i] C[i])
    (hLen : ∀ i, Classes.length Γ[i] (q i) ≤ 1 / 48)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    (u : ActualPDE.Surface Δ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Δ u)
    (hcusp : hu.2.toLp u ∈ Cusps.cuspidalSubspace D)
    (hE : ActualDualEnergy.energy Δ hG (hu.2.toLp u) ≠ ⊤) :
    (∫⁻ p in ⋃ i, U[i], ENNReal.ofReal (‖u p‖ ^ 2) ∂OrbitSurface.area Δ) ≤
      ENNReal.ofReal (4 * (1 + 8 * Real.pi)) * ActualDualEnergy.energy Δ hG (hu.2.toLp u) := by
  let := Fintype.ofFinite ι
  apply actual_disjoint_pants_cuspidal_mass_le Δ hf F hs hd z hz
    hShort hχ hDisj D j c hj hG u hu hcusp hE
  intro i
  exact actual_original_short_pants_neumann_gap Δ hf F hs hd (z i) (hz i) (hB i) (hχ i)
    (c i) (q i) (hWaist i) (hLen i) _ _

end WP.V5.Spectral.ShortPantsResidual
