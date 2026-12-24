import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFibreMean

/-! Use masses from the base atlas to average metrics on the additional marked line. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) (R : P.Pairs) {B : Q.Pairs}
    {N : ℕ} (U : P.FiniteCover N)

open Pieces.Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} (m : Fin N → Hermitian.Metric (line B l))
    {i : Index Z} {j : Index Y} {x : Model d} {z : ℂ} {a : ℂ → Model e}

local notation "W" r => mass R (FiniteCover.normalized R U r) j x

theorem fibreMean_frame (hx : x ∈ (P j).coordinates.domain)
    (ha : ∀ᶠ w in 𝓝 z, a w ∈ (Q i).coordinates.domain ∧
      Nonempty (P.curve (F.onIndex i) (F.onChart i (a w)) ⟶ P.curve j x))
    (hf : ∀ r, (W r) ≠ 0 → LogFrame (Fibre.logMetric (m r) i ∘ a) z) :
    LogFrame (Fibre.logMetric (F.fibreMean R U m) i ∘ a) z := by
  let f (r : Fin N) := if (W r) = 0 then fun _ : ℂ => (0 : ℝ)
    else Fibre.logMetric (m r) i ∘ a
  have hp (r : Fin N) : LogFrame (f r) z := by
    unfold f
    split
    · exact LogFrame.constant 0
    next h => exact hf r h
  apply LogFrame.weighted (fun r => W r) f hp
  filter_upwards [ha] with w hw
  rw [Function.comp_apply,F.fibreMean_log R U m]
  apply Finset.sum_congr rfl
  intro r _
  have heq : F.baseWeight R U r i (a w) = (W r) :=
    mass_invariant R _ (F.mapsChart i hw.1) hx hw.2.some
  rw [heq]
  unfold f
  split
  next h => rw [h,zero_mul,zero_mul]
  rfl

theorem fibreMean_flat (hx : x ∈ (P j).coordinates.domain)
    (ha : ∀ᶠ w in 𝓝 z, a w ∈ (Q i).coordinates.domain ∧
      Nonempty (P.curve (F.onIndex i) (F.onChart i (a w)) ⟶ P.curve j x))
    (hf : ∀ r, (W r) ≠ 0 → LogFrame (Fibre.logMetric (m r) i ∘ a) z)
    {u Ω f : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (he : u =ᶠ[𝓝 z] Fibre.logMetric (F.fibreMean R U m) i ∘ a)
    (hΩ : Ω z = Pieces.Moving.FibreIntegral.Plane.dd u z)
    {v : ℂ → ℂ} (hv : AnalyticAt ℂ v z) (hn : v z ≠ 0)
    {η : ℝ → ℝ} (hk : η =ᶠ[𝓝 (u z + Real.log (Complex.normSq (v z)))] id)
    (hg : ∀ᶠ w in 𝓝 z, f w = η (u w + Real.log (Complex.normSq (v w)))) :
    FlatAt Ω f z :=
  ((F.fibreMean_frame R U m hx ha hf).congr he).retained_flat hu hΩ hv hn hk hg

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
