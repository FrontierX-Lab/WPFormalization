import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSmoothLift
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductLift

/-! A smooth comparison through a point yields an analytic local section of the forgetful chart. -/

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

theorem Landing.section_of_smooth {D : Family g n} [IsAffine D.base] {P : Pieces Y d}
    {C : LocalChart D.ground e} (L : Landing D C P) {x : Model e} (hx : x ∈ C.domain)
    {V : Scheme.{0}} (u : V ⟶ L.chart.W) (w : Point V)
    (hw : w ≫ u = L.point x) (hs : Smooth (u ≫ L.chart.span.right)) :
    ∃ f : Model d → Model e, AnalyticAt ℂ f (L.map x) ∧ f (L.map x) = x ∧
      ∀ᶠ z in 𝓝 (L.map x), L.map (f z) = z := by
  let A := L.chart.span
  let T := (P L.chart.target).coordinates
  let _ : IsAffine (P L.chart.target).B := (P L.chart.target).affine
  let y := L.map x
  have hy : y ∈ T.domain := L.maps hx
  have hw' : w ≫ u ≫ A.right = T.point y := by
    rw [← Category.assoc,hw]
    exact L.right x hx
  obtain ⟨b,hb,hp,ha⟩ := smooth_lift (u ≫ A.right) (T.analytic y hy) hw'
  let a := fun z => b z ≫ u
  have ht : AnalyticPoints a y := ha.comp u
  have hl := ht.comp A.left
  have he : a y = L.point x := (congrArg (· ≫ u) hb).trans hw
  have hp' : ∀ᶠ z in 𝓝 y, a z ≫ A.right = T.point z := by
    filter_upwards [hp] with z hz
    exact (Category.assoc _ _ _).trans hz
  have hg : ∀ᶠ z in 𝓝 y, (a z ≫ A.left) ≫ D.ground = 𝟙 _ := by
    filter_upwards [hp',T.isOpen.mem_nhds hy] with z hz hz'
    rw [Category.assoc,A.comm,← Category.assoc,hz]
    exact T.ground_eq hz'
  have hw₁ : a y ≫ A.left = C.point x := by rw [he]; exact L.left x hx
  let f := fun z => C.read (a z ≫ A.left)
  have hf : AnalyticAt ℂ f y := C.read_analytic hl
  have hf₀ : f y = x := by dsimp only [f]; rw [hw₁, C.read_point hx]
  have hr := C.recovers hl hg hx hw₁
  have hu : ∀ᶠ z in 𝓝 y, a z = L.point (f z) := by
    apply unique_germ A.left ht (precompose (L.regular _ (hf₀.symm ▸ hx)) hf)
    · exact he.trans (congrArg L.point hf₀.symm)
    filter_upwards [hr] with z hz
    exact hz.2.trans (L.left _ hz.1).symm
  refine ⟨f, hf, hf₀, ?_⟩
  filter_upwards [hu,hr,hp',T.isOpen.mem_nhds hy] with z hz hr' hp'' hz'
  apply T.injOn (L.maps hr'.1) hz'
  exact (L.right _ hr'.1).symm.trans ((congrArg (· ≫ A.right) hz.symm).trans hp'')


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
