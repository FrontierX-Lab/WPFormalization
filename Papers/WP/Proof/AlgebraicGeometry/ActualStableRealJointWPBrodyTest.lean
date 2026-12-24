import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyNormalFamily

/-! Limits of analytic disks on stable marked families. -/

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

theorem Plot.through_open (r : W ⟶ X) [IsOpenImmersion r] (b : ℂ → Point W)
    (ha : Plot a z) (he : ∀ᶠ w in 𝓝 z, b w ≫ r = a w) : Plot b z := by
  obtain ⟨T,hT,t,ht,y,hy⟩ := through (b z)
  obtain ⟨d,hd,hf⟩ := ha.lift (t ≫ r) (v := y)
    (by rw [← Category.assoc,hy,he.self_of_nhds])
  refine ⟨T,hT,t,d,hd,?_⟩
  filter_upwards [he,hf] with w hw hw'
  apply (cancel_mono r).mp
  rw [Category.assoc,hw,hw']

theorem Converges.map {f : I → Point W} {w : Point W}
    (h : Converges f L w) (r : W ⟶ X) {g : I → Point X}
    (he : ∀ᶠ i in L, f i ≫ r = g i) : Converges g L (w ≫ r) := by
  obtain ⟨T,hT,j,b,y,hb,rfl,hb'⟩ := h
  refine ⟨T,hT,j ≫ r,b,y,hb,Category.assoc _ _ _ |>.symm,?_⟩
  filter_upwards [he,hb'] with i hi hi'
  rw [← Category.assoc,hi',hi]

theorem Converges.through_open {f : I → Point X} (r : W ⟶ X) [IsOpenImmersion r]
    {v : Point W} (h : Converges f L (v ≫ r)) {b : I → Point W}
    (he : ∀ᶠ i in L, b i ≫ r = f i) : Converges b L v := by
  obtain ⟨T,hT,t,ht,y,hy⟩ := through v
  obtain ⟨c,hc,hc'⟩ := h.lift (t ≫ r) (w := y) (by rw [← Category.assoc,hy])
  refine ⟨T,hT,t,c,y,hc,hy,?_⟩
  filter_upwards [he,hc'] with i hi hi'
  apply (cancel_mono r).mp
  rw [Category.assoc,hi,hi']

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
