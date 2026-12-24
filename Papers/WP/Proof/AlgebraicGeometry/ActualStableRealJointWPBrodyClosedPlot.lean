import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyOmit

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

theorem Plot.fibre (f : X ⟶ Y) [IsAffine Y] (v : Point Y) [IsClosedImmersion v]
    (ha : Plot a z) (h : ∀ w, a w ≫ f = v) :
    Plot (fun w => pullback.lift (a w) (𝟙 k₀)
      (show a w ≫ f = 𝟙 _ ≫ v by rw [h,Category.id_comp])) z := by
  classical
  obtain ⟨T,hT,j,b,hb,he⟩ := ha
  let l := pullback.fst (j ≫ f) v
  let t (w : ℂ) (hw : b w ≫ j = a w) : Point (pullback (j ≫ f) v) :=
    pullback.lift (b w) (𝟙 k₀) (by rw [← Category.assoc,hw,h,Category.id_comp])
  let c (w : ℂ) := if hw : b w ≫ j = a w then t w hw else t z he.self_of_nhds
  have hc : ∀ᶠ w in 𝓝 z, c w ≫ l = b w := by
    filter_upwards [he] with w hw
    simp only [c,dite_eq_left hw,t,l,pullback.lift_fst]
  let r : pullback (j ≫ f) v ⟶ pullback f v :=
    pullback.lift (l ≫ j) (pullback.snd (j ≫ f) v)
      (by rw [Category.assoc]; exact pullback.condition)
  refine ⟨_,inferInstance,r,c,?_,?_⟩
  · filter_upwards [hb,hc.eventually_nhds] with w hw hw' s
    obtain ⟨u,rfl⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine l).2 s
    apply (hw u).congr
    filter_upwards [hw'] with y hy
    rw [← hy,← eval_comp]
    rfl
  · filter_upwards [he,hc] with w hw hw'
    apply (cancel_mono (pullback.fst f v)).mp
    simp only [r,Category.assoc,pullback.lift_fst]
    rw [← Category.assoc,hw',hw]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
