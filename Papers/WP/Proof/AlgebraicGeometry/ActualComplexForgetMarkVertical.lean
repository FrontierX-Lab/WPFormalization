import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkTestInclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkTangent
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchEvaluation
/-! Embed a genuine fibre disk in an affine open of the family and retain its tangent. -/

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

open Deligne.MarkTest
local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {R : Type} [CommRing R] (G : StableMarkedCurveFamily (pt R) g n)
local notation "X" => G.prestable.curve
local notation "π₁" => G.prestable.projection

theorem constant_jet {W : Scheme.{0}} [IsAffine W] {b : Model 1 → Point W} {z : Model 1}
    (ha : AnalyticPoints b z) (r : W ⟶ pt R) (w : Point (pt R))
    (h : ∀ᶠ y in 𝓝 z, b y ≫ r = w) (v : Model 1) :
    Jet.point ha v ≫ r = Jet.base ≫ w := by
  have hw : AnalyticPoints (fun _ : Model 1 => w) 0 :=
    Eventually.of_forall fun _ _ => analyticAt_const
  have he := Jet.push ha hw r (fun _ => 0) (differentiableAt_const _) rfl h v
  rw [fderiv_const_apply, _root_.zero_apply, Jet.point_zero] at he
  exact he

namespace Disk

variable {Y : Scheme.{0}} {q : Y ⟶ k} (D : Disk q)

theorem coord_near {A : Model 1 → Prop} (h : ∀ᶠ z in 𝓝 (0 : ℂ), A (D.coord z)) :
    ∀ᶠ y in 𝓝 (D.coord 0), A y := by
  let f (y : Model 1) := y 0 - D.c
  have ht : Tendsto f (𝓝 (D.coord 0)) (𝓝 0) := by
    have hh : Continuous f := (continuous_apply 0).sub continuous_const
    simpa [f, coord] using hh.continuousAt (x := D.coord 0) |>.tendsto
  filter_upwards [ht.eventually h] with y hy
  have e : D.coord (f y) = y := by
    ext i
    rw [Subsingleton.elim i 0]
    simp [f, coord]
  rwa [e] at hy

theorem vertical_lift (u : Y ⟶ X) [IsAffineHom u] [Mono u]
    (w : Point (pt R)) (h : u ≫ π₁ = q ≫ w)
    (U : (X).affineOpens) (hu : ⊤ ≤ (D.point 0 ≫ u) ⁻¹ᵁ U.val) :
    letI : IsAffine U.val := U.property
    ∃ (b : Model 1 → Point U.val) (hb : AnalyticPoints b (D.coord 0)),
      (∀ᶠ z in 𝓝 (0 : ℂ), b (D.coord z) ≫ U.val.ι = D.point z ≫ u) ∧
      (Jet.point hb (fun _ => 1) ≫ U.val.ι) ≫ π₁ = Jet.base ≫ w ∧
      Jet.point hb (fun _ => 1) ≠ Jet.point hb 0 := by
  let _ : IsAffine U.val := U.property
  let V := u ⁻¹ᵁ U.val
  let _ : IsAffine V := IsAffineHom.isAffine_preimage U.val U.property
  let j := u ∣_ U.val
  have hj : j ≫ U.val.ι = V.ι ≫ u := morphismRestrict_ι _ _
  let _ : Mono j := mono_of_mono_fac hj
  have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) D.r := mem_closedBall_self D.pos.le
  obtain ⟨b, hb, he, hn⟩ := D.lift_tangent hz (U := V) hu
  let c (v : Model 1) := b v ≫ j
  have hc : AnalyticPoints c (D.coord 0) := hb.comp j
  have he' : ∀ᶠ z in 𝓝 (0 : ℂ), c (D.coord z) ≫ U.val.ι = D.point z ≫ u := by
    filter_upwards [he] with z hz'
    rw [show c (D.coord z) = b (D.coord z) ≫ j from rfl, Category.assoc, hj, ← Category.assoc, hz']
  refine ⟨c, hc, he', ?_, ?_⟩
  · rw [Category.assoc]
    apply constant_jet hc
    apply D.coord_near
    filter_upwards [he', closedBall_mem_nhds _ D.pos] with z hz' ht
    rw [← Category.assoc, hz', Category.assoc, h, ← Category.assoc, D.ground_eq ht,
      Category.id_comp]
  · rw [← Jet.point_comp hb hc j (Eventually.of_forall fun _ => rfl),
      ← Jet.point_comp hb hc j (Eventually.of_forall fun _ => rfl)]
    exact fun e => hn ((cancel_mono j).mp e)

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
