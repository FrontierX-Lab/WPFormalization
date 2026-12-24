import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeSmoothTest

/-! Analytic smoothing parameters in the chosen base coordinates of an arbitrary relative node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)


open Filter Forget.Fibre
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z : Scheme.{0}} {g n d : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

variable {j : Z ⟶ F.prestable.curve} [Etale j]
    (C : ActualRelativeStandardNodeChart F.prestable.projection j)

attribute [local instance] ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

variable [IsAffine S] {s : Model d → Point S} {x : Model d} (hs : AnalyticPoints s x)

include C in
theorem function_of_chart (m : k ⟶ Z) (he : (m ≫ j) ≫ p = s x) (v₀ : Model d)
    (hn : ¬ ∃ w : D ⟶ F.prestable.curve, red ≫ w = m ≫ j ∧ w ≫ p = Jet.point hs v₀) :
    ∃ f : Model d → ℂ, AnalyticAt ℂ f x ∧ f x = 0 ∧
      (∀ v, fderiv ℂ f x v = 0 ↔
        ∃ w : D ⟶ F.prestable.curve, red ≫ w = m ≫ j ∧ w ≫ p = Jet.point hs v) ∧
      ∀ᶠ y in 𝓝 x, Smooth (pullback.snd p (s y)) → f y ≠ 0 := by
  have ht : special C m ≫ C.v = s x := by
    rw [Category.assoc,C.projection_eq] at he
    simpa only [special,Category.assoc] using he
  obtain ⟨u,hu⟩ := affine_lift C.v hs ht
  let t := Jet.point hu.analytic
  have hr (v : Model d) : red ≫ t v = special C m :=
    (Jet.point_red hu.analytic v).trans hu.at_center
  have hp (v : Model d) : t v ≫ C.v = Jet.point hs v :=
    point_comp hs hu.analytic C.v hu.projects v
  have h₀ : ¬ ∃ w : D ⟶ F.prestable.curve, red ≫ w = m ≫ j ∧ w ≫ p = t v₀ ≫ C.v := by
    rw [hp]; exact hn
  obtain ⟨ha,r,hr₀,hq⟩ := lift_zero F C m _ (hr v₀) h₀
  let V (a : C.coeff) (y : Model d) :=
    complexPointEval (u y) ((Scheme.ΓSpecIso (CommRingCat.of C.coeff)).inv a)
  have eV (a : C.coeff) (y : Model d) : V a y = pull (u y) a := (element _ _).symm
  let f := V C.smoothing
  have hv (a : C.coeff) : AnalyticAt ℂ (V a) x := by
    exact hu.analytic.self_of_nhds _
  have hd (y : Model d) (h : AnalyticPoints u y) (v : Model d) :
      (pull (Jet.point h v) C.smoothing).snd = fderiv ℂ f y v := by
    rw [jet_element,Jet.point_value]
    rfl
  have ht' (v : Model d) : fderiv ℂ f x v = 0 ↔
      ∃ w : D ⟶ F.prestable.curve, red ≫ w = m ≫ j ∧ w ≫ p = Jet.point hs v := by
    rw [← hp,criterion C m _ (hr v₀) h₀ _ (hr v)]
    exact Iff.symm (congrArg (· = 0) (hd x hu.analytic v) |>.to_iff)
  have hr' : V r x ≠ 0 := by rw [eV,hu.at_center]; exact hr₀
  have hn₀ : fderiv ℂ f x v₀ ≠ 0 := fun e => hn ((ht' v₀).mp e)
  have hc : ContinuousAt (fun y => fderiv ℂ f y v₀) x :=
    ((hv _).fderiv.continuousAt.clm_apply continuousAt_const)
  refine ⟨f,hv _,by unfold f; rw [eV,hu.at_center,ha],ht',?_⟩
  filter_upwards [hc.eventually_ne hn₀,(hv r).continuousAt.eventually_ne hr',
    hu.projects,eventually_eventually_nhds.mpr hu.analytic] with y hdy hry hpy huy
  intro hy hf
  have hhy : AnalyticPoints u y := huy
  apply hdy
  rw [← hd y hhy v₀]
  unfold f at hf
  rw [eV] at hry hf
  exact hq (u y) hry hf _ (Jet.point_red hhy v₀) (by rwa [hpy])

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
