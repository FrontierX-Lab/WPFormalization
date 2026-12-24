import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNObservationInverse

/-! Extract a smooth relative displacement from a family of scalar observations. -/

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
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

open scoped Manifold
namespace Origin


namespace Observation

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

theorem extract {I : Type} (f : I → E × H → ℝ) (g : I → E → ℝ)
    (x y : E) (t : E × E → H) (ht : ContinuousAt t (x, y))
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) (x, t (x, y)))
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) y) (he : ∀ i, f i (x, t (x, y)) = g i y)
    (hi : ∀ v : H, (∀ i, fderiv ℝ (f i) (x, t (x, y)) (0, v) = 0) → v = 0) :
    ∃ φ : E × E → H, ContDiffAt ℝ 1 φ (x, y) ∧
      ∀ᶠ p in 𝓝 (x, y), (∀ i, f i (p.1, t p) = g i p.2) → φ p = t p := by
  let a := (x, t (x, y))
  let d := fun i => fderiv ℝ (f i) a
  obtain ⟨s, hs⟩ := finite_detectors (fun i => (d i).comp (ContinuousLinearMap.inr ℝ E H)) hi
  let F := fun p : E × H => (p.1, fun i : s => f i p)
  let G := fun p : E × E => (p.1, fun i : s => g i p.2)
  have hc : ContDiffAt ℝ 1 F a :=
    contDiffAt_fst.prodMk (contDiffAt_pi.mpr fun i => hf i)
  have hd : HasFDerivAt F ((ContinuousLinearMap.fst ℝ E H).prod
      (ContinuousLinearMap.pi fun i : s => d i)) a :=
    (ContinuousLinearMap.fst ℝ E H).hasFDerivAt.prodMk
      (hasFDerivAt_pi.mpr fun i => ((hf i).differentiableAt one_ne_zero).hasFDerivAt)
  have hi' : ∀ v, fderiv ℝ F a v = 0 → v = 0 := by
    rintro ⟨u, v⟩ hu
    rw [hd.fderiv] at hu
    have : u = 0 := congrArg Prod.fst hu
    subst u
    exact Prod.ext rfl (hs v fun i h => congrFun (congrArg Prod.snd hu) ⟨i, h⟩)
  obtain ⟨ψ, hψ, hq⟩ := left_inverse F a hc hi'
  have hG : ContDiffAt ℝ 1 G (x, y) :=
    contDiffAt_fst.prodMk (contDiffAt_pi.mpr fun i => (hg i).comp (x, y) contDiffAt_snd)
  have he' : F a = G (x, y) := Prod.ext rfl (funext fun i => he i)
  rw [he'] at hψ
  refine ⟨Prod.snd ∘ ψ ∘ G, contDiffAt_snd.comp _ (hψ.comp _ hG),?_⟩
  have ha : ContinuousAt (fun p : E × E => (p.1, t p)) (x, y) :=
    continuousAt_fst.prodMk ht
  filter_upwards [ha.eventually hq] with p hp
  intro h
  have eq : F (p.1, t p) = G p := Prod.ext rfl (funext fun i => h i)
  change (ψ (G p)).2 = _
  rw [← eq, hp]

end Observation

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
