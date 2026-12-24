import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchLiftedChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDiskNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerRationalFrameNaturality

/-! Derivative of the inclusion in the given ambient coordinates of the new mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "t" => lifted D R hx p s hs

local notation "C₀" => Pieces.curve P j x
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p
local notation "u" => fibreMap p s hs
open Deligne.MarkTest
variable [IsOpenImmersion p]

variable (U : (pullback (P.family j).family.prestable.projection p).affineOpens)
    (c : Γ(pullback (P.family j).family.prestable.projection p, U.val))
    (hc : (actualStableMarkingDivisorIdeal
      (cartesianStableFamily (P.family j).family p)).ideal U = Ideal.span {c})

def markValue (y : Model e) := reading U.val c ((t) y)

local notation "f₀" => Patch.markValue D R hx p s hs U c

include hc in
theorem mark_transverse (hu : ⊤ ≤ (t) (D.a 0) ⁻¹ᵁ U.val) (hz : (f₀) (D.a 0) = 0) :
    fderiv ℂ (f₀) (D.a 0) ≠ 0 := by
  let _ : Mono (u) := fibre_mono hx p s hs
  let _ : IsAffineHom (u) := fibre_affine p s hs
  have h₀ : (0 : ℂ) ∈ closedBall (0 : ℂ) D.disk.r := mem_closedBall_self D.disk.pos.le
  have hu' := hu
  rw [D.fibre_at R hx p s hs h₀] at hu'
  have hh : (f₀) ∘ D.a =ᶠ[𝓝 0] fun z => reading U.val c (D.disk.point z ≫ u) := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) D.disk.pos] with z h
    rw [Function.comp_apply, markValue, D.fibre_at R hx p s hs h]
  have hn := D.disk.transverse G (u) (s x) (fibre_snd p s hs) U hu' c hc
    (hh.self_of_nhds.symm.trans hz)
  have hf : AnalyticAt ℂ (f₀) (D.a 0) := D.reading_analytic R hx p s hs c h₀ hu
  intro he
  apply hn
  rw [← hh.deriv_eq, ← fderiv_apply_one_eq_deriv,
    fderiv_comp _ hf.differentiableAt (D.analytic _ h₀).differentiableAt,
    ContinuousLinearMap.comp_apply, he, _root_.zero_apply]

include hc in
theorem mark_zero {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (hu : ⊤ ≤ (t) (D.a z) ⁻¹ᵁ U.val) :
    (f₀) (D.a z) = 0 ↔ ∃ i, D.disk.point z = (C₀).prestable.marks i := by
  let _ := Deligne.Adjunction.separated G
  let _ : Mono (u) := fibre_mono hx p s hs
  have he (i : Fin n) : (C₀).prestable.marks i ≫ (u) = s x ≫ (G).prestable.marks i := by
    apply (cancel_mono (pullback.fst pr p)).mp
    rw [Category.assoc, fibre_fst, Category.assoc]
    change pullback.lift _ _ _ ≫ _ = s x ≫ pullback.lift _ _ _ ≫ _
    rw [pullback.lift_fst, pullback.lift_fst, ← Category.assoc, hs.self_of_nhds]
  rw [markValue, reading_eq c hu]
  refine (test G ((t) (D.a z)) U hu c hc).trans ?_
  have hbase : (t) (D.a z) ≫ (G).prestable.projection = s x := (D.lifted_at R hx p s hs hz).2
  refine exists_congr fun i => ?_
  rw [hbase, D.fibre_at R hx p s hs hz, ← he, cancel_mono]

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
