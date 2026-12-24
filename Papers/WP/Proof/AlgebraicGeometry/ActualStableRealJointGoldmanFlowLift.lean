import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFlow

/-! A lifted flow and an ordinary developing map determine all the frame derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {p : ℂ} {q : ℂ → ℂ} {J : E →L[ℝ] E} {φ : E × ℂ → ℝ}
    {v : E} {A : ℝ × ℂ → SL₂}

local notation "D₀" => (ver E 1, ver E Complex.I)

def HorizontalFlow (J : E →L[ℝ] E) (φ : E × ℂ → ℝ) (v x : E)
    (q : ℂ → ℂ) (p : ℂ) (A : ℝ × ℂ → SL₂) : Prop :=
  let L := lift D₀ (basePair J v) (asComplex φ)
  ∃ (F : ℝ × ℂ → ℂ) (c : ℝ × ℂ → ℝ),
    ContDiffAt ℝ ∞ F (0, p) ∧ ContDiffAt ℝ ∞ c (0, p) ∧ c (0, p) = 0 ∧
    (∀ᶠ y in 𝓝 p, F (0, y) = q y) ∧
    (∀ᶠ y in 𝓝 p, temporal F y = L (x, q y)) ∧
    (∀ᶠ y in 𝓝 p, temporal c y = (dz D₀ L (x, q y)).im) ∧
    ∀ᶠ s in 𝓝 (0 : ℝ), ModelFrame φ (x + s • v) p s A F c

theorem flow_derivative (hφ : ContDiff ℝ ∞ φ) (hq : DifferentiableAt ℝ q p)
    (h : HorizontalFlow J φ v x q p A) (w : ℂ) :
    HorizontalFrame J φ v (x, q p) (fderiv ℝ q p w) A p w := by
  obtain ⟨F,c,hF,hc,h₀,hinit,ht,hθ,hm⟩ := h
  let L := lift D₀ (basePair J v) (asComplex φ)
  have hl : SmoothAt L (x, q p) := lift_smooth (asComplex_smooth hφ.contDiffAt) _ _
  have hk : Tendsto (fun s : ℝ => (s, p)) (𝓝 0) (𝓝 (0, p)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  refine ⟨fun t => (x + t • v, F (t, p)),spatial F p w,fun t => c (t, p),spatial c p w,
    ?_,horizontal_motion (L := L) hF ht.self_of_nhds,space_initial
      (hF.differentiableAt (by simp)) hinit w,
    horizontal_space hF hq (hl.differentiableAt (by simp)) ht w,h₀,?_,
    horizontal_angle hc hq (dz_smooth hl _) hθ w,?_⟩
  · simp [hinit.self_of_nhds]
  · rw [← hθ.self_of_nhds]
    exact time_derivative (hc.differentiableAt (by simp))
  have h₁ := hk.eventually ((hF.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))
  have h₂ := hk.eventually ((hc.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp))
  filter_upwards [h₁,h₂,hm] with t h₁ h₂ h₃
  exact directed_model (h₁.differentiableAt one_ne_zero) (h₂.differentiableAt one_ne_zero)
    h₃ w

open scoped UpperHalfPlane
variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


theorem uniformizing_of_flow {U : V → ℂ → ℝ → PSL2}
    {Valid : S.Index → ℂ → (ℂ → ℂ) → Prop}
    (h : letI := S.finite; Hyperbolic S.curvature φ)
    (he : ∀ v a y, y ∈ half → ∀ᶠ t : ℝ in 𝓝 0,
      U v (deckMap (u x) a y) t = (u (x + t • v)).val.hom a * U v y t)
    (hl : ∀ l p q, Valid l p q →
      (letI := S.finite; locus S.cover l (q p)) ∧ DifferentiableAt ℝ q p ∧
      ∃ m : PSL2, ∀ v, ∃ A : ℝ × ℂ → SL₂, LocalFrame (U v) p A ∧ proj (A (0, p)) = m ∧
        HorizontalFlow J₀ (φ l) (c₀ v) (c₀ x) q p A)
    (hp : ∀ p ∈ half, ∃ l q, 0 < wt S l (q p) ∧ Valid l p q)
    (ht : ∀ a : M.geometricAut, ∃ o : ℍ, ∀ j : Fin d₀, ∃ (R : Cut D j) (s : ℝ),
      s * s = 1 ∧ ends R = [] ∧ ChartTiling S Valid R s (moved C a u x) o) :
    Uniformizing S D C φ u := by
  let _ := S.finite
  refine uniformizing_of_frames S h ⟨he,?_⟩ ?_ hp ht
  · intro v p hq
    obtain ⟨l,q,_,hv⟩ := hp p hq
    obtain ⟨_,_,m,hm⟩ := hl l p q hv
    obtain ⟨A,ha,_⟩ := hm v
    exact ⟨A,ha⟩
  intro l p q hv
  obtain ⟨hz,hq,m,hm⟩ := hl l p q hv
  apply moving_patch_of_horizontal S (h.1 l) hz hq m
  intro v
  obtain ⟨A,ha,he,hf⟩ := hm v
  exact ⟨A,ha,he,flow_derivative (h.1 l) hq hf⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
