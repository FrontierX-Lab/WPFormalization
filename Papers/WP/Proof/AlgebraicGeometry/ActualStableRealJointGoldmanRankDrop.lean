import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourDeck

/-! Control singular chart values and changes of local representative, with their signs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem zero_origin (q : X₀) :
    raw (sectionFN F (zero_is_section (intrinsicFN F))) q = raw (intrinsicFN F) q := by
  let B := intrinsicFN F
  have h := angular_gap F (probes_around F) (base_waist B q)
  change raw B q - raw B (basePoint B q) = raw F q - raw F (basePoint B q) at h
  rw [base_angle, sub_zero] at h
  change raw F q - raw F (zeroSection B (waistPoint F q)) = raw B q
  rw [point_independent B F]
  exact h.symm

theorem cuff_zero_origin (m : V → X₀) (x v w : V) :
    cuffPairing (sectionFN F (zero_is_section (intrinsicFN F))) m x v w =
      cuffPairing (intrinsicFN F) m x v w := by
  simp only [cuffPairing, angleVelocity, zero_origin]

theorem cuff_germ {m' : V → X₀} (h : m =ᶠ[𝓝 x] m') (v w : V) :
    cuffPairing F m x v w = cuffPairing F m' x v w := by
  apply Finset.sum_congr rfl
  intro i _
  have he : cuff D i ∘ m =ᶠ[𝓝 x] cuff D i ∘ m' := h.fun_comp _
  have ht : (fun z => raw F (m z) i) =ᶠ[𝓝 x] fun z => raw F (m' z) i :=
    h.mono fun _ hz => congrArg (fun q => raw F q i) hz
  simp only [angleVelocity, dir, he.fderiv_eq, ht.fderiv_eq]

theorem cuff_rank_drop (hd : d₀ = 1)
    (hm : DifferentiableAt ℝ (coords F ∘ m) x)
    (hh : ¬Function.Injective (fderiv ℝ (coords F ∘ m) x)) (v w : V) :
    cuffPairing F m x v w = 0 := by
  rw [Function.Injective] at hh
  push Not at hh
  obtain ⟨p, q, he, hn⟩ := hh
  let z := p - q
  have hz : fderiv ℝ (coords F ∘ m) x z = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr he)
  have hl (k : Fin d₀) : fderiv ℝ (cuff D k ∘ m) x z = 0 := by
    rw [cuff_derivative F m k hm, hz, split_length, Pi.zero_apply]
  have ht (k : Fin d₀) : angleVelocity F m x z k = 0 := by
    let A : V →L[ℝ] ℝ := ContinuousLinearMap.proj (ordered d₀ (.inr k))
    have ha : (fun y => raw F (m y) k) = A ∘ (coords F ∘ m) := by
      funext y
      change _ = (split g n (coords F (m y))).2 k
      rw [coords, MeasurableEquiv.apply_symm_apply]
      rfl
    rw [angleVelocity, dir, ha, fderiv_comp x A.differentiableAt hm,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, hz, map_zero]
  apply skew_plane hd (cuffFunctional F m x) (cuff_skew F m x) (sub_ne_zero.mpr hn) _ v w
  intro r
  change cuffPairing F m x r z = 0
  simp only [cuffPairing, hl, ht, zero_mul, mul_zero, sub_zero, Finset.sum_const_zero]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
