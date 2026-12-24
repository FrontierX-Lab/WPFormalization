import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapJet

/-! A local reading of the genuine twice-forgotten pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)

local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₁" => source hr
local notation "Q₂" => source h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁

open Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing

local notation "SW" => movedClosed (arrows h₁) (atlas h₂) h₂ (swapFresh n) 2
local notation "M₁" => MarkedMap.map (markedProjection h₁)
local notation "T₁" => promote (inside hr)

local notation "Y₀" => realDiagram (comparisons hr)
local notation "M₀" => MarkedMap.map (markedProjection hr)
local notation "d₀" => WP.dimension g n
local notation "V₀" => RealModel d₀
local notation "c₀" => complexify d₀
local notation "J₀" => Index (families hr)
local notation "Q₀" => domains hr

def both (w : (Y₀).closedForms 2) := upper hr ((M₀).closed 2 w)

theorem both_read (w : (Y₀).closedForms 2) {i : J₂} {x : V₂}
    (hx : x ∈ (Y₂).chart i) :
    ∃ (l : J₀) (f : V₂ → V₀), ContDiffAt ℝ ∞ f x ∧ f x ∈ (Y₀).chart l ∧
      (both hr w).val.val i x =
        (w.val.val l (f x)).compContinuousLinearMap (fderiv ℝ f x) ∧
      ∀ᶠ y in 𝓝 x, Smooth ((Q₂).curve i (c₂ y)).prestable.projection →
        deletesTwo ((Q₂).curve i (c₂ y)) ((Q₀).curve l (c₀ (f y))) := by
  let v := (M₁).onChart i
  have hv : ContDiffAt ℝ ∞ v x := ((M₁).smooth i).contDiffAt
    (((Y₂).chartOpen i).mem_nhds hx)
  obtain ⟨j,b,hb⟩ := path_to (inside hr) ((M₁).mapsChart i hx)
  have h := hb.self_of_nhds
  let u := (M₀).onChart j
  have hu : ContDiffAt ℝ ∞ u (b (v x)) := ((M₀).smooth j).contDiffAt
    (((Y₁).chartOpen j).mem_nhds h.2.1)
  refine ⟨(M₀).onIndex j,u ∘ b ∘ v,hu.comp x (h.1.comp x hv),
    (M₀).mapsChart j h.2.1,?_,?_⟩
  · rw [both,upper,LocalMap.closed_apply _ _ _ _ hx]
    let q := (M₀).closed 2 w
    change (Transfer.value (inside hr) q.val _ _).compContinuousLinearMap _ = _
    rw [value_read _ _ ((M₁).mapsChart i hx) h]
    dsimp only [q]
    rw [LocalMap.closed_apply _ _ _ _ h.2.1,
      fderiv_comp x (hu.differentiableAt (by simp))
        ((h.1.comp x hv).differentiableAt (by simp)),
      fderiv_comp x (h.1.differentiableAt (by simp)) (hv.differentiableAt (by simp))]
    rfl
  filter_upwards [((Y₂).chartOpen _).mem_nhds hx, hv.continuousAt.eventually hb]
    with y hy hb' hs
  have ha := deletes_at (F) hy hs
  let e := hb'.2.2.self_of_nhds.some
  have hs' := smooth_of_iso (C := (Q₁).curve j (c₁ (b (v y))))
    (D := (domains h₁).curve ((M₁).onIndex i) (c₁ (v y)))
    (smooth_of_iso hs ha.choose ha.choose_spec.1) e.iso e.hom_over
  exact deletes.compose ha e (deletes_at (Drop.forget hr) hb'.2.1 hs')

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
