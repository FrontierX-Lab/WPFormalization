import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCuffPlane

/-! Identify the oriented Goldman and cuff pairings after any change of marking. -/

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

theorem cuff_surface (hd : d₀ = 1) (hu : Regular u x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b)
    {γ : ℝ → V} (hγ : γ 0 = x) (hs : ContDiffAt ℝ 1 γ 0)
    (hc : ∀ᶠ t in 𝓝 0, Moves D j ((Z₀) x) ((Z₀) (γ t)) t) (v w : V) :
    cuffPairing (intrinsicFN F) (Z₀) x v w = surfaceFunctional hu R hp w v := by
  let A := intrinsicFN F
  let B (v : V) := surfaceFunctional hu R hp v + cuffFunctional A (Z₀) x v
  have hb (v w : V) : B v w = -B w v := by
    change surfaceFunctional hu R hp v w + cuffPairing A (Z₀) x v w =
      -(surfaceFunctional hu R hp w v + cuffPairing A (Z₀) x w v)
    rw [surface_skew hu R hp, cuff_skew A, neg_add]
  have ha := (intrinsic_regular F (represented_raw hu)).differentiableAt one_ne_zero
  have ht := twist_derivative A (Z₀) j ha γ hγ (hs.differentiableAt one_ne_zero) hc
  have hn : deriv γ 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    have he := split_twist_right g n j j
    rw [← ht, split_twist, Pi.zero_apply, ite_eq_left rfl] at he
    exact zero_ne_one he
  have hk (v : V) : B v (deriv γ 0) = 0 := by
    obtain ⟨I, hi⟩ := peripheral_caps hu R hp v
    obtain ⟨K, hK⟩ := peripheral_caps hu R hp (deriv γ 0)
    change surfaceFunctional hu R hp v (deriv γ 0) +
      cuffPairing A (Z₀) x v (deriv γ 0) = 0
    rw [surface_skew hu R hp, ← surface_integral hu R hp hi hK,
      paired_motion F hu (moving_twist F (j := j) hu hγ hs hc) R v hi hK,
      cuff_twist A ha ht, neg_add_cancel]
  have h := skew_plane hd B hb hn hk v w
  change surfaceFunctional hu R hp v w + cuffPairing A (Z₀) x v w = 0 at h
  rw [surface_skew hu R hp, neg_add_eq_zero] at h
  exact h.symm

theorem cuff_moved {α : Type*} (B : FreeGroup α ≃* Word)
    (hd : d₀ = 1) (hu : Regular u x)
    (hf : Function.Injective (fderiv ℝ (coords (intrinsicFN F) ∘ (Z₀)) x))
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b)
    (b : MappingClass P M) (v w : V) :
    cuffPairing (intrinsicFN F) (BorderedWP.move P L C b ∘ (Z₀)) x v w =
      surfaceFunctional hu R hp w v := by
  obtain ⟨γ, hγ, hs, hc⟩ := marked_twist_lift F C b (represented_raw hu) hf j
  let _ := M.inner_normal
  obtain ⟨a, hb⟩ := QuotientGroup.mk_surjective (b : M.geometricAut ⧸ M.inner)
  change mappingClassOf P M a = b at hb
  subst b
  have he : BorderedWP.move P L C (mappingClassOf P M a) ∘ (Z₀) =
      BorderedWP.toMarkedClass ∘ moved C a u :=
    funext fun z => C.on_representatives a (u z)
  rw [he] at hc ⊢
  exact (cuff_surface F hd (regular_moved C a hu) R hp hγ hs hc v w).trans
    (free_surface_moved C B a hu R hp v w)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
