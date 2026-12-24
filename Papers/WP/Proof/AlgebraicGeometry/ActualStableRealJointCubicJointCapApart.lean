import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapSupport

/-! Uniform separation of the two compact curvature representatives. -/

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

theorem apart {t u : Fin n} (htu : t ≠ u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (i : J₂) (x : V₂), x ∈ (Y₂).chart i →
      (localized h₁ t.succ ε).curvature.val i x = 0 ∨
      (wrong hr u ε).val.val i x = 0 := by
  let U := cover h₁
  let B (ε : ℝ) (i : J₂) (x : V₂) :=
    (localized h₁ t.succ ε).curvature.val i x = 0 ∨ (wrong hr u ε).val.val i x = 0
  have hc (j : Fin (Drop.finite h₁).choose) :
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ y ∈ (U.piece j).realSupport, 0 < ε → B ε (U.piece j).target y := by
    refine (U.piece j).compactReal.eventually_forall_of_forall_eventually ?_
    intro x hx
    have hz : x ∈ (Y₂).chart (U.piece j).target := (U.piece j).inside hx
    by_cases h : (sectionAt h₁ t.succ).coord (U.piece j).target x = 0
    · filter_upwards [wrong_zero hr hz htu h] with p hp hε using Or.inr (hp hε)
    filter_upwards [local_zero h₁ hz h] with p hp hε using Or.inl (hp hε)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr hc),
    self_mem_nhdsWithin] with ε hε he i x hx
  obtain ⟨j,a,rfl,hj,ha,hy⟩ := Collision.hits_support (arrows h₁) U i x hx
  have hz : B ε a.j ((Y₂).arrow a x) := by
    rw [hj]
    exact hε j _ hy he
  rcases hz with hz|hz
  · left
    refine ((Y₂).compatible (localized h₁ t.succ ε).curvature a ha).trans ?_
    exact (congrArg (fun w : ModelForm V₂ 2 => w.compContinuousLinearMap
      (fderiv ℝ ((Y₂).arrow a) x)) hz).trans rfl
  right
  refine ((Y₂).compatible (wrong hr u ε).val a ha).trans ?_
  exact (congrArg (fun w : ModelForm V₂ 2 => w.compContinuousLinearMap
    (fderiv ℝ ((Y₂).arrow a) x)) hz).trans rfl

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the additive coefficient groups inside the graded direct sum.
set_option maxHeartbeats 1500000 in
-- The identification in degrees two and four uses the actual quotient product.
theorem separate_classes {I A : Type} {d : ℕ} (C : OpenSmoothChartArrows I A (Fin d → ℝ))
    (w z : C.closedForms 2) (h : ∀ i x, x ∈ C.chart i →
      w.val.val i x = 0 ∨ z.val.val i x = 0) :
    C.evenCohomologyClass 1 w * C.evenCohomologyClass 1 z = 0 := by
  classical
  have he : C.closedWedge 2 2 w z = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext i x
    rw [closedWedge_val,wedge_apply]
    have hz : w.val.val i x = 0 ∨ z.val.val i x = 0 :=
      if hx : x ∈ C.chart i then h i x hx else .inl (w.val.property.2.1 i x hx)
    rcases hz with hz|hz
    · rw [hz,map_zero]
      rfl
    rw [hz,map_zero]
    rfl
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := C.evenClassGCommRing.toGCommSemiring
  rw [evenCohomologyClass,evenCohomologyClass,DirectSum.of_mul_of]
  change DirectSum.of C.evenClass 2 ((C.exactForms 4).mkQ (C.closedWedge 2 2 w z)) = 0
  rw [he,map_zero,map_zero]

theorem wrong_product {t u : Fin n} (htu : t ≠ u) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), collisionClass h₁ t.succ * represent h₁ (wrong hr u ε) = 0 := by
  filter_upwards [apart hr htu] with ε he
  have h := separate_classes (Y₂) (cotangentForm (localized h₁ t.succ ε)) (wrong hr u ε) he
  have hc : (Y₂).evenCohomologyClass 1 (cotangentForm (localized h₁ t.succ ε)) =
      collisionClass h₁ t.succ :=
    (exceptionWeight (baseCover h₁) (cover h₁) (markedProjection h₁) t.succ).nearZero_class
      (sectionAt h₁ t.succ) _ ε
  rw [hc] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
