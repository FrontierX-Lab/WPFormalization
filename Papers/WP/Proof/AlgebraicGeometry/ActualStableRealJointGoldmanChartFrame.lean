import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanNormalizedFrame

/-! Pullback of the model connection along a holomorphic developing coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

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


open scoped Real

def chartMatrix (g l : ℂ → ℂ) (q : ℂ) (θ : ℝ) :=
  model (g q).re (Real.sqrt (g q).im) (branchAngle (l q) θ)

variable {g l : ℂ → ℂ} {q : ℝ → ℂ} {θ : ℝ → ℝ} {w l' : ℂ} {κ : ℝ}

theorem branch_jet (hl : HasDerivAt l l' (q 0)) (hq : HasDerivAt q w 0)
    (hθ : HasDerivAt θ κ 0) :
    HasDerivAt (fun r => branchAngle (l (q r)) (θ r)) (((l' * w).im + κ) / 2) 0 := by
  have hm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hl.comp 0 hq)
  exact (((hm.sub_const (π / 2)).add hθ).div_const 2)

theorem matrix_connection {A : ℝ × ℂ → SL₂} {s : ℝ} {p b : ℂ}
    (ha : DifferentiableAt ℝ (mat A) (s, p)) (M : Mat)
    (he : ∀ᶠ r in 𝓝 (0 : ℝ), mat A (s, p + r • b) = M * chartMatrix g l (q r) (θ r))
    (hg : HasDerivAt g (Complex.exp (l (q 0))) (q 0)) (hy : 0 < (g (q 0)).im)
    (hl : HasDerivAt l l' (q 0)) (hq : HasDerivAt q w 0) (hθ : HasDerivAt θ κ 0) :
    connection A p b s =
      sl (scale (chartDensity (l (q 0)) (g (q 0)).im) * (Complex.exp (-Complex.I * θ 0) * w))
        ((-1 / 4) * chartSpin (l (q 0)) (l' * w) w (g (q 0)).im + κ / 2) := by
  have hx : HasDerivAt (fun r => (g (q r)).re) (Complex.exp (l (q 0)) * w).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hg.comp 0 hq)
  have hs : HasDerivAt (fun r => (g (q r)).im) (Complex.exp (l (q 0)) * w).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hg.comp 0 hq)
  refine Eq.trans ?_ (model_normalized (l (q 0)) (l' * w) w (θ 0) κ hy)
  exact model_germ (x := fun r => (g (q r)).re) (s := fun r => Real.sqrt (g (q r)).im)
    (θ := fun r => branchAngle (l (q r)) (θ r)) ha M he hx (hs.sqrt hy.ne')
    (Real.sqrt_pos.mpr hy).ne' (branch_jet hl hq hθ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E × ℂ → ℝ} {x : E} {z : ℂ}

theorem chart_spin (hs : ContDiff ℝ ∞ φ) (w : ℂ)
    (hg : HasDerivAt g (Complex.exp (l z)) z) (hy : 0 < (g z).im)
    (hl : HasDerivAt l l' z) (he : ∀ᶠ y in 𝓝 z, φ (x, y) = chartDensity (l y) (g y).im) :
    dir (ver E (Complex.I * w)) φ (x, z) = chartSpin (l z) (l' * w) w (g z).im := by
  let r := fun t : ℝ => z + t • (Complex.I * w)
  have hr : HasDerivAt r (Complex.I * w) 0 := by
    simpa [r] using (((hasDerivAt_id' (0 : ℝ)).smul_const (Complex.I * w)).const_add z)
  have hz : r 0 = z := by simp [r]
  have ha : HasDerivAt (g ∘ r) (Complex.I * (Complex.exp (l z) * w)) 0 := by
    rw [mul_left_comm]
    exact (show HasDerivAt g (Complex.exp (l z)) (r 0) from hz.symm ▸ hg).comp 0 hr
  have hb : HasDerivAt (l ∘ r) (Complex.I * (l' * w)) 0 := by
    rw [mul_left_comm]
    exact (show HasDerivAt l l' (r 0) from hz.symm ▸ hl).comp 0 hr
  have hm : 0 < ((g ∘ r) 0).im := by simpa [hz] using hy
  have hd := density_derivative ha hb hm
  have hc := (hs.differentiable (by simp) (x, r 0)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_const _ x).prodMk hr)
  rw [Function.comp_apply,hz] at hd
  rw [hz] at hc
  apply hc.unique
  exact hd.congr_of_eventuallyEq ((hr.continuousAt.tendsto.eventually
    (show ∀ᶠ y in 𝓝 (r 0), φ (x, y) = chartDensity (l y) (g y).im from hz.symm ▸ he)))
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
