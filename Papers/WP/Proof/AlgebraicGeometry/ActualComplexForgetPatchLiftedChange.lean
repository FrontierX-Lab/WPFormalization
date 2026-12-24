import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchLifted

/-! The lifted point on the relative curve and its projection agree
on the actual moving sheets. -/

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

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

variable {T : Scheme.{0}} (p : T ⟶ (P.family j).base)
    (s : Model d → Point T)
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))

variable (E : Patch F (P.curve j x))
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]

local notation "t" => lifted D R hx p s hs
local notation "L₀" => sheet D R hx he hY hZ

theorem along_sheet {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∀ᶠ w in 𝓝 (x,z), (t) ((L₀) w) ≫ pullback.fst pr p = D.familyPoint R hx he hY hZ w ∧
      (t) ((L₀) w) ≫ pullback.snd pr p = s w.1 := by
  obtain ⟨ha,hb⟩ := D.sheet_near R hx he hY hZ hz
  have ht := ha.continuousAt.tendsto
  rw [D.sheet_at R hx he hY hZ hz] at ht
  filter_upwards [ht.eventually (D.lifted_near R hx p s hs hz),hb] with w hw hw'
  exact ⟨hw.1,hw.2.trans (congrArg s hw'.2.2.1)⟩

variable [IsOpenImmersion p] [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "N" => cross D E R hx he hY hZ
local notation "L₁" => sheet E R hx he hY hZ

theorem lifted_change {z : ℂ} (hz : z ∈ D.disk.overlap E.disk) :
    ∀ᶠ w in 𝓝 (x,z), E.lifted R hx p s hs ((L₁) ((N) w)) = (t) ((L₀) w) ∧
      (t) ((L₀) w) ≫ pullback.snd pr p = s w.1 := by
  obtain ⟨ha,hb⟩ := D.cross_overlap E R hx he hY hZ hz
  obtain ⟨ht,h⟩ := D.disk.moves E.disk hz
  have hd := ball_subset_closedBall hz.1
  have he' := ball_subset_closedBall ht
  have hu := ha.continuousAt.tendsto
  rw [D.cross_at E R hx he hY hZ hd he' h] at hu
  filter_upwards [D.along_sheet R hx p s hs he hY hZ hd,
    hu.eventually (E.along_sheet R hx p s hs he hY hZ he'),hb] with w h₁ h₂ h₃
  exact ⟨(cancel_mono (pullback.fst pr p)).mp (h₂.1.trans (h₃.trans h₁.1.symm)),h₁.2⟩

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
