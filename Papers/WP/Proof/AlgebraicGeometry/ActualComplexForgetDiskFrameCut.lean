import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFrameCut
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFrameBound
/-! Smooth fields obtained by cutting logarithms separately in each local branch. -/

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

namespace System

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]

include R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))


def CompatibleLog (f : Fin S.size → Model e → ℝ) : Prop :=
  (∀ i z, z ∈ (K i) → InFrame m (I i) (f i) ((L i) (x, z)) ∨
    Escapes (f i) ((L i) (x, z))) ∧
  (∀ i j z, z ∈ ((U).change i j).coord.source →
    ∀ᶠ p in 𝓝 (x, z), f i ((L i) p) = f j ((L j) (((U).change i j).F p)))

theorem cut_field (f : Fin S.size → Model e → ℝ)
    (hf : S.CompatibleLog R hx he hY hZ m f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (h₀ : φ 0 = 0) :
    ∃ s : Relative.Field (U), ∀ i z, z ∈ (K i) →
      s.val i =ᶠ[𝓝 (x, z)] (φ ∘ f i) ∘ (L i) := by
  apply S.field_of_compatible R hx he hY hZ (fun i => φ ∘ f i)
  · intro i z hz
    have ha := ((S.patch i).sheet_near R hx he hY hZ hz).1
    filter_upwards [ha.eventually_analyticAt, ha.continuousAt.tendsto.eventually
      (smooth_cut (hf.1 i z hz) hφ hk h₀)] with p hp h
    exact h.comp p (hp.contDiffAt.restrict_scalars ℝ)
  · intro i j z hz
    exact (hf.2 i j z hz).mono fun _ hp => congrArg φ hp

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
