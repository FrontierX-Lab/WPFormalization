import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneOutsideNorm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNodeLocus

/-! Even on a singular fibre the determinant symbols and markings miss the nodes. -/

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


namespace System

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

open Deligne Deligne.Symbol Moving

variable {j : Index Y} {x : Model d} {k₀ : DetFrames P} {W : NormalWindow k₀ j}
local notation "C₀" => Pieces.curve P j x
local notation "o" => IsLocalRing.closedPoint ℂ

theorem divisor_smooth {b c : ℕ} {D : Cut C b c} (h : Evaluation.Geometric D) (hb : 0 < b)
    {z : Point C.prestable.curve} (hz : z ∈ Evaluation.support D) :
    SmoothAt C.prestable.projection (z o) := by
  obtain ⟨i,A,rfl⟩ := hz
  obtain ⟨T,he⟩ := A.has_disk hb h
  rw [← he]
  have hs := Submersion.chart_smooth T.A
  exact ⟨T.U,T.j,T.immersion,T.localPoint 0 o,rfl,RationalGluing.smooth_open_dimension C T.j⟩

theorem window_smooth (hw : x ∈ W.domain) (hg : Evaluation.GeometricSolution (C₀) (W.solution x hw))
    {z : Point (C₀).prestable.curve} (hz : z ∈ windowSites hw) :
    SmoothAt (C₀).prestable.projection (z o) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hg
  rcases hz with (((h|h)|h)|h)|⟨i,rfl⟩
  · exact divisor_smooth h₁ (by decide) h
  · exact divisor_smooth h₂ (by decide) h
  · exact divisor_smooth h₃ (by decide) h
  · exact divisor_smooth h₄ (by decide) h
  let L := (C₀).prestable.smoothMarks i
  let _ := L.open_j
  let _ := L.smooth
  exact ⟨L.U,L.j,L.open_j,L.sectionLift o,
    congrArg (fun z : Point (C₀).prestable.curve => z o) L.factor,
    RationalGluing.smooth_open_dimension (C₀) L.j⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
