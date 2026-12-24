import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyPropagate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEtaleSheet

/-! Reading limits of analytic disks in an open chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

structure Approaches (P : Point X → Prop) (F : I → ℂ → Point X) (L : Filter I)
    (a : ℂ → Point X) : Prop where
  varies : ∃ z, a z ≠ a 0
  analytic : ∀ z, Plot a z
  tends : ∀ z, Converges (fun t : I × ℂ => F t.1 t.2) (L ×ˢ 𝓝 z) (a z)
  ordinary : ∀ z, ∀ᶠ t in L ×ˢ 𝓝 z, Plot (F t.1) t.2 ∧ P (F t.1 t.2)

theorem Plot.restrict_chart (r : W ⟶ X) [IsOpenImmersion r]
    (b : ℂ → Point W) (ha : Plot a z)
    (he : ∀ᶠ w in 𝓝 z, b w ≫ r = a w) : AnalyticPoints b z := by
  obtain ⟨c,hc,hc'⟩ := ha.lift _ he.self_of_nhds
  have h : b =ᶠ[𝓝 z] c :=
    (he.and hc').mono fun _ hw => (cancel_mono (r)).mp (hw.1.trans hw.2.symm)
  unfold AnalyticPoints RegularNear at *
  filter_upwards [hc,eventually_eventually_nhds.mpr h] with w hw hw' r
  exact (hw r).congr (hw'.mono fun _ hy => by dsimp; rw [hy])

theorem Converges.read_mono {b : I → Point W} (r : W ⟶ X) [IsOpenImmersion r]
    {g : I → Point X} {y : Point W} (h : Converges g L (y ≫ r))
    (he : ∀ᶠ i in L, b i ≫ r = g i) : PointLimit b L y := by
  obtain ⟨c,hc,he'⟩ := h.lift r rfl
  exact hc.congr ((he'.and he).mono fun _ hi => (cancel_mono r).mp (hi.1.trans hi.2.symm))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
