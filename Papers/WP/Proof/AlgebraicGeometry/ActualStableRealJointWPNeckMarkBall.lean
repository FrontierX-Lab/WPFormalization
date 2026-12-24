import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkTransfer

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

theorem collision_ball (hx : x ∈ (Q i).coordinates.domain) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((j₁).symm x) = 0) (A : ℝ) (ha : 2 < A) :
    ∀ᶠ y in 𝓝 x, ∀ (_ : Smooth ((Q).curve i y).prestable.projection),
      ∃ (r : ℝ) (f : ℂ → Point ((Q).curve i y).prestable.curve) (a : ℂ),
        (∀ z, f z ≫ ((Q).curve i y).prestable.projection = 𝟙 _) ∧ Set.InjOn f (ball 0 r) ∧
        f 0 = ((Q).curve i y).prestable.marks t.succ ∧ f a = ((Q).curve i y).prestable.marks 0 ∧
        0 < ‖a‖ ∧ A * ‖a‖ < r ∧ ∀ z ∈ ball 0 r, Brody.Plot f z ∧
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
  obtain ⟨r,L,hr₀,hL,H⟩ := Sheet.marked_neighborhood F.old (s x) t a ha' hc
  have ts : Tendsto s (𝓝 x) (Sheet.around (s x)) := Sheet.tendsto_around.mpr
    fun b => ((B.analytic x hx).self_of_nhds b).continuousAt.tendsto
  have hA : 0 < A := by linarith
  filter_upwards [ts.eventually H,B.isOpen.eventually_mem hx,
    (hL.comp ts).eventually (ball_mem_nhds _ (div_pos hr₀ hA))] with y hy hy' hl hs
  let _ : IsClosedImmersion (s y) :=
    isClosedImmersion_of_comp_eq_id ((Q).family i).ground _ (B.ground_eq hy')
  obtain ⟨b,hf,hi,hb,he,hp⟩ := hy
  obtain ⟨f,hf',hi',hb',he',hn,hp'⟩ :=
    Projection.transfer_ball ((Q).family i) F (s y) hr hs t b (L (s y)) r hf hi hb he hp
  refine ⟨r,f,L (s y),hf',hi',hb',he',hn,?_,hp'⟩
  change L (s y) ∈ ball (0 : ℂ) (r / A) at hl
  rwa [mem_ball,dist_zero_right,lt_div_iff₀ hA,mul_comm] at hl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
