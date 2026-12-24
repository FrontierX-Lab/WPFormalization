import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanChartFrame

/-! Coordinate data identifying the pulled-back connection without prescribing its derivative. -/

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
    {φ : E × ℂ → ℝ} {A : ℝ × ℂ → SL₂} {s : ℝ} {p b : ℂ}

def FrameAt (A : ℝ × ℂ → SL₂) (s : ℝ) (p b : ℂ) (φ : E × ℂ → ℝ)
    (x : E × ℂ) (w : ℂ) (θ κ : ℝ) : Prop :=
  ∃ (g l : ℂ → ℂ) (q : ℝ → ℂ) (β : ℝ → ℝ) (M : Mat),
    q 0 = x.2 ∧ β 0 = θ ∧ HasDerivAt q w 0 ∧ HasDerivAt β κ 0 ∧
    HasDerivAt g (Complex.exp (l (q 0))) (q 0) ∧ 0 < (g (q 0)).im ∧
    DifferentiableAt ℂ l (q 0) ∧
    (∀ᶠ y in 𝓝 (q 0), φ (x.1, y) = chartDensity (l y) (g y).im) ∧
    ∀ᶠ r in 𝓝 (0 : ℝ), mat A (s, p + r • b) = M * chartMatrix g l (q r) (β r)

theorem chart_connection {x : E × ℂ} {w : ℂ} {θ κ : ℝ}
    (hs : ContDiff ℝ ∞ φ) (ha : DifferentiableAt ℝ (mat A) (s, p))
    (h : FrameAt A s p b φ x w θ κ) :
    connection A p b s =
      sl (root φ x * (Complex.exp (-Complex.I * θ) * w))
        ((-1 / 4) * dir (ver E (Complex.I * w)) φ x + κ / 2) := by
  obtain ⟨g,l,q,β,M,hx,ht,hq,hβ,hg,hy,hl,hφ,he⟩ := h
  have hk := chart_spin hs w hg hy hl.hasDerivAt hφ
  rw [matrix_connection ha M he hg hy hl.hasDerivAt hq hβ,ht,← hφ.self_of_nhds,← hk,hx]
  rfl

local notation "D₀" => (ver E 1, ver E Complex.I)

def HorizontalFrame (J : E →L[ℝ] E) (φ : E × ℂ → ℝ) (v : E) (x : E × ℂ)
    (w : ℂ) (A : ℝ × ℂ → SL₂) (p b : ℂ) : Prop :=
  let L := lift D₀ (basePair J v) (asComplex φ)
  ∃ (c : ℝ → E × ℂ) (t : ℝ → ℂ) (θ κ : ℝ → ℝ),
    c 0 = x ∧ HasDerivAt c (v, L x) 0 ∧
    t 0 = w ∧ HasDerivAt t (rd (ver E w) L x) 0 ∧
    θ 0 = 0 ∧ HasDerivAt θ (dz D₀ L x).im 0 ∧
    HasDerivAt κ (rd (ver E w) (dz D₀ L) x).im 0 ∧
    ∀ᶠ s in 𝓝 (0 : ℝ), FrameAt A s p b φ (c s) (t s) (θ s) (κ s)

theorem horizontal_connection {J : E →L[ℝ] E} {v : E} {x : E × ℂ} {w : ℂ}
    (hs : ContDiff ℝ ∞ φ) (ha : ContDiffAt ℝ ∞ (mat A) (0, p))
    (h : HorizontalFrame J φ v x w A p b) :
    CartanPath J φ v x w (connection A p b) := by
  obtain ⟨c,t,θ,κ,hc,hd,hw,ht,h₀,hθ,hκ,he⟩ := h
  refine ⟨c,t,θ,κ,hc,hd,hw,ht,h₀,hθ,hκ,?_⟩
  have hh : ∀ᶠ y in 𝓝 ((0 : ℝ), p), ContDiffAt ℝ 1 (mat A) y :=
    (ha.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have hk : Tendsto (fun t : ℝ => (t, p)) (𝓝 0) (𝓝 (0, p)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  filter_upwards [he,hk.eventually hh] with t ht hk
  exact chart_connection hs (hk.differentiableAt one_ne_zero) ht

variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


theorem moving_patch_of_horizontal {U : V → ℂ → ℝ → PSL2} {p : ℂ} {q : ℂ → ℂ}
    {l : S.Index} (hs : ContDiff ℝ ∞ (φ l))
    (hl : letI := S.finite; locus S.cover l (q p))
    (hq : DifferentiableAt ℝ q p) (m : PSL2)
    (h : ∀ v : V, ∃ A : ℝ × ℂ → SL₂, LocalFrame (U v) p A ∧ proj (A (0, p)) = m ∧
      ∀ w, HorizontalFrame J₀ (φ l) (c₀ v) (c₀ x, q p) (fderiv ℝ q p w) A p w) :
    MovingPatch S φ U l p q := by
  let _ := S.finite
  refine ⟨hl,hq,m,fun v => ?_⟩
  obtain ⟨A,ha,hm,he⟩ := h v
  exact ⟨A,ha,hm,fun w => horizontal_connection hs ha.self_of_nhds.1 (he w)⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
