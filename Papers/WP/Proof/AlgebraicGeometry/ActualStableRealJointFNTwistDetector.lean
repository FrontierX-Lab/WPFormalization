import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNShift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNObservationDisplacement

/-! All translates of separating holonomy observations detect every infinitesimal twist. -/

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

local notation "Test" => Set ((V → X₀) × V)

namespace Observation

def translated (u : V → X₀) (e : X₀ → ℝ) (s : L₀) (p : V × L₀) : ℝ :=
  e (shift F (u p.1) (p.2 + s))

theorem translate_constant (u : V → X₀) (e : X₀ → ℝ) (x : V) (b v : L₀)
    (h : ∀ s, ContDiffAt ℝ 1 (translated F u e s) (x, b))
    (hd : ∀ s, fderiv ℝ (translated F u e s) (x, b) (0, v) = 0) :
    e (shift F (u x) v) = e (u x) := by
  let f := fun t : ℝ => e (shift F (u x) (t • v))
  have hf (r : ℝ) : HasDerivAt f 0 r := by
    let p := fun t : ℝ => (x, b + (t - r) • v)
    let s := r • v - b
    have hp : HasDerivAt p (0, v) r := by
      refine (hasDerivAt_const _ x).prodMk ?_
      simpa using ((((hasDerivAt_id' r).sub_const r).smul_const v).const_add b)
    have he : p r = (x, b) := by simp [p]
    have ht : DifferentiableAt ℝ (translated F u e s) (p r) := by
      rw [he]
      exact (h s).differentiableAt one_ne_zero
    have hc := ht.hasFDerivAt.comp_hasDerivAt r hp
    rw [he, hd] at hc
    have eq : translated F u e s ∘ p = f := by
      funext t
      have hs : b + (t - r) • v + s = t • v := by
        rw [sub_smul]
        unfold s
        abel
      change e (shift F (u x) (b + (t - r) • v + s)) = _
      rw [hs]
    exact eq ▸ hc
  have hh := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) 1 0
  simpa only [f, one_smul, zero_smul, shift_zero] using hh

variable {I : Type}

def Varies (S : Test) (a : I → X₀ → ℝ) : Prop :=
  ∀ u x, (u, x) ∈ S → ∀ i t, ContDiffAt ℝ 1 (fun p : V × L₀ =>
    a i (shift F (u p.1) p.2)) (x, t)

theorem regular_translate (S : Test) (a : I → X₀ → ℝ) (ha : Varies F S a)
    (u : V → X₀) (x : V) (hu : (u, x) ∈ S) (i : I) (s t : L₀) :
    ContDiffAt ℝ 1 (translated F u (a i) s) (x, t) := by
  exact (ha _ _ hu i (t+s)).comp (f := fun p : V × L₀ => (p.1, p.2+s)) (x, t)
    (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))

theorem detects (S : Test) (a : I → X₀ → ℝ) (ha : Varies F S a)
    (hinj : ∀ x y, (∀ i, a i x = a i y) → x = y) (u : V → X₀) (x : V)
    (hu : (u, x) ∈ S) (b v : L₀)
    (hd : ∀ p : I × L₀, fderiv ℝ (translated F u (a p.1) p.2) (x, b) (0, v) = 0) :
    v = 0 := by
  apply shift_injective F (u x)
  rw [shift_zero]
  exact hinj _ _ fun i => translate_constant F u (a i) x b v
    (fun s => regular_translate F S a ha u x hu i s b) fun s => hd (i, s)

end Observation

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
