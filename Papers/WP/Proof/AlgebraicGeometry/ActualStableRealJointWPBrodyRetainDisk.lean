import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyKept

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

variable (C : StableMarkedCurveFamily Y g (n + 1))
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "σ₀" => C.prestable.marks

open Clutch.Contract Forget Forget.Fibre
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp

variable (q : Y ⟶ k₀)
    {u : I → Point Y} {v : Point Y} {D : I → ℂ → Point C.prestable.curve}
local notation "p₀" => (π₀) ≫ q
local notation "K₀" => closedBall (0 : ℂ) 1


def CoverDisk (p : Point Y) (B : ℂ → Point (T₀)) : Prop :=
  B 0 = p ≫ (σ₀) 0 ∧ Smooth (cartesianStableFamily C p).prestable.projection ∧
    ∀ z ∈ ball (0 : ℂ) 2, Plot B z ∧ B z ≫ (π₀) = p ∧
      ∀ i : Fin n, B z ≠ p ≫ (σ₀) i.succ

variable {S : Scheme.{0}} (j : S ⟶ Y) [IsOpenImmersion j]
    (h : SelectedChart.StaysStable Submersion.keep (cartesianStableFamily C j))

theorem CoverDisk.lift {B : ℂ → Point (T₀)} {y : Point S}
    (hb : CoverDisk C (y ≫ j) B) :
    ∃ b : ℂ → Point (pullback (π₀) j),
      ∀ z ∈ ball (0 : ℂ) 2, b z ≫ pullback.fst (π₀) j = B z ∧
        b z ≫ pullback.snd (π₀) j = y ∧ Plot b z ∧ Ordinary (after C j h) (b z) := by
  classical
  let a (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) :=
    pullback.lift (B z) y (hb.2.2 z hz).2.1
  let b (z : ℂ) := if hz : z ∈ ball (0 : ℂ) 2 then a z hz else a 0 (mem_ball_self (by norm_num))
  let r := pullback.fst (π₀) j
  have he (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) : b z ≫ r = B z := by
    simp only [b,dite_eq_left hz,a,r,pullback.lift_fst]
  refine ⟨b,fun z hz => ?_⟩
  have ht : b z ≫ pullback.snd (π₀) j = y := by
    simp only [b,dite_eq_left hz,a,pullback.lift_snd]
  refine ⟨he z hz,ht,(hb.2.2 z hz).1.through_open r b
    ((isOpen_ball.eventually_mem hz).mono he),?_⟩
  unfold Ordinary
  change b z ≫ (after C j h).prestable.projection = y at ht
  refine ⟨after_smooth C j h _ ?_,fun i hi => (hb.2.2 z hz).2.2 i ?_⟩
  · rw [ht]
    exact hb.2.1
  rw [ht] at hi
  rw [← he z hz,hi,Category.assoc,Category.assoc]
  exact congrArg (fun t => y ≫ t)
    (cartesianMarks_fst (π₀) j (σ₀) C.prestable.section_eq i.succ)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
