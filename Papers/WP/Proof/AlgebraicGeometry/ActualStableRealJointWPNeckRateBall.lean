import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRateMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkBall
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSimple
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionUnit

/-! Relative disks for the two labels which collide after forgetting. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale Forget Forget.Fibre Pieces Clutch.Contract
open Collision (stable_succ)
open WP.Geometry.Prestable

attribute [local instance] finiteType PointedPrestableFamily.lfp

variable {g n : ℕ} (hr : 2 < 2 * g + n)
    (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "Q" => source hr
local notation "D₀" => Projection.model (stableSystem hr) (source hr) i
local notation "G" => StableMarkedFamilyOver.family (Pieces.family (source hr) i)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "j₁" => complexify (WP.dimension g (n + 1))

open Metric

theorem collision_rate (hx : x ∈ (Q i).coordinates.domain) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((j₁).symm x) = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ᶠ y in 𝓝 x, ∀ (_ : Smooth ((Q).curve i y).prestable.projection),
      ∃ (f : ℂ → Point ((Q).curve i y).prestable.curve) (a : ℂ),
        (∀ z, f z ≫ ((Q).curve i y).prestable.projection = 𝟙 _) ∧ Set.InjOn f (ball 0 r) ∧
        f 0 = ((Q).curve i y).prestable.marks t.succ ∧ f a = ((Q).curve i y).prestable.marks 0 ∧
        0 < ‖a‖ ∧ ‖a‖ ≤ C * ‖(forget hr).density i t y‖ ∧
        ∀ z ∈ ball 0 r, Brody.Plot f z ∧
          ∀ l, f z = ((Q).curve i y).prestable.marks l → l = t.succ ∨ l = 0 := by
  let F := (D₀)
  let B := (Q i).coordinates
  let s := B.point
  let _ := (Q i).affine
  let _ := ((Q).family i).noetherian
  have h : (forget hr).density i t x = 0 := by
    change (forget hr).density i t ((j₁) ((j₁).symm x)) = 0 at hz
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hz
  let a := (G).prestable.marks 0 ≫ F.c
  have ha' : a ≫ F.old.prestable.projection = 𝟙 _ := by
    unfold a
    rw [Category.assoc,F.over_base,(G).prestable.section_eq]
  have hc : s x ≫ a = s x ≫ F.old.prestable.marks t := ((forget hr).zero_iff hr i t hx).mp h
  obtain ⟨r,L,hr₀,hA,hL,H⟩ := Sheet.marked_rate F.old (B.analytic x hx) t a ha' hc
  have ts : Tendsto s (𝓝 x) (Sheet.around (s x)) := Sheet.tendsto_around.mpr
    fun b => ((B.analytic x hx).self_of_nhds b).continuousAt.tendsto
  have ho := B.isOpen.eventually_mem hx
  have hf := ts.eventually H
  have hl := (hL.comp ts).eventually (ball_mem_nhds _ hr₀)
  have hv : ∀ᶠ y in 𝓝 x, (forget hr).density i t y = 0 → (L ∘ s) y = 0 := by
    filter_upwards [hf,ho,hl] with y hy hy' hl' hy₀
    obtain ⟨b,-,hi,hb,he,-⟩ := hy
    have hm : s y ≫ a = s y ≫ F.old.prestable.marks t :=
      ((forget hr).zero_iff hr i t hy').mp hy₀
    exact hi hl' (mem_ball_self hr₀) (he.trans (hm.trans hb.symm))
  obtain ⟨v,hv'⟩ := (forget hr).density_simple hr (atlas hr) (atlas (stable_succ hr)) i hx t h
  have hn : fderiv ℂ ((forget hr).density i t) x ≠ 0 := fun e =>
    hv' (by rw [e]; rfl)
  obtain ⟨u,hu,he⟩ := Division.divides hA ((forget hr).analytic_density i t x hx) h hn hv
  refine ⟨r,‖u x‖ + 1,hr₀,by positivity,?_⟩
  filter_upwards [hf,ho,he,hu.continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one _))] with y hy hy' hl' hu' hs
  let _ : IsClosedImmersion (s y) :=
    isClosedImmersion_of_comp_eq_id ((Q).family i).ground _ (B.ground_eq hy')
  obtain ⟨b,hf,hi,hb,he,hp⟩ := hy
  obtain ⟨f,hf',hi',hb',he',hn,hp'⟩ :=
    Projection.transfer_ball ((Q).family i) F (s y) hr hs t b (L (s y)) r hf hi hb he hp
  refine ⟨f,L (s y),hf',hi',hb',he',hn,?_,hp'⟩
  rw [show L (s y) = _ from hl', norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hu') (norm_nonneg _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
