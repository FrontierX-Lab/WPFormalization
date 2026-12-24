import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEvaluationGerm

/-! The two expressions in the same metric frame determine the
values of the localized difference at all auxiliary points.
The metric itself cancels before integration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

open ArbitraryLogarithmic WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections TopologicalSpace

namespace Evaluation

variable {g n k l u v d e : ℕ} {F : StableMarkedCurveFamily ground g n}
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve
local notation "O" => Split.opens F
local notation "U" => Split.units F
local notation "E" => actualAffineSectionRing_gradeInclusion q O U
local notation "p₀" => IsLocalRing.closedPoint ℂ
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "dom" => Split.W O
variable {D : Cut F d u}

variable {i : Fin u} (A : Place D i)
    {j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}
    {x : Triple F} (p b : Data x k l)

open Metric
open FibreIntegral

variable {ι : Type} [Fintype ι] {C : Plane.Cover ι} (s t : Plane.Field C)

structure Centre (D : Cut F d u) (i : Fin u) (p b : Data x k l)
    (s t : Plane.Field C) where
  place : Place D i
  patch : Forget.Fibre.Disk F.prestable.projection
  center : patch.point 0 = place.point
  idx : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size
  at_frame : ⊤ ≤ place.point ⁻¹ᵁ dom idx
  label : ι
  full : ∀ᶠ w in 𝓝 (0 : ℂ), C.weight label label w = 1
  metric : ∀ᶠ w in 𝓝 (0 : ℂ), ∃ m : ℝ,
    s.val label w = m + Real.log (Complex.normSq (rational p patch idx w)) ∧
    t.val label w = m + Real.log (Complex.normSq (rational b patch idx w))

theorem Centre.exists_disk (J : Centre D i p b s t) (hr : 2 < 2 * g + n)
    (hp : Apart p.cubic D) (hq : Apart p.quad D) (hb : Apart b.cubic D) (hc : Apart b.quad D) :
    ∃ B : Disk (relative p b D i), ∀ w ∈ closedBall (0 : ℂ) B.radius,
      C.weight J.label J.label w = 1 ∧
      C.tests.eval (s.asTest - t.asTest) (J.label,w) = Real.log (Complex.normSq (B.unit w)) := by
  obtain ⟨hf,fn'⟩ := regular J.place p J.patch J.at_frame hr J.center hp hq
  obtain ⟨hg,gn⟩ := regular J.place b J.patch J.at_frame hr J.center hb hc
  obtain ⟨B,hB,_,hs⟩ := choose_radius J.place p b J.patch J.at_frame hr J.center hp hq hb hc
    ((J.full.and J.metric).and
      ((hf.continuousAt.eventually_ne fn').and (hg.continuousAt.eventually_ne gn)))
  refine ⟨B,?_⟩
  intro w hw
  obtain ⟨⟨hu,m,hm,hm'⟩,hn,hn'⟩ := hs w hw
  refine ⟨hu,?_⟩
  rw [Plane.Field.difference,hm,hm',hB]
  exact difference p b J.patch w hn hn' m

theorem centres (J : ∀ i, Centre D i p b s t) (hr : 2 < 2 * g + n)
    (hp : Apart p.cubic D) (hq : Apart p.quad D) (hb : Apart b.cubic D) (hc : Apart b.quad D) :
    ∃ B : Disks p b D (ι × ℂ), Nonempty (Plane.Centers C B) ∧
      B.Reads (C.tests.eval (s.asTest - t.asTest)) := by
  choose R hR using fun i => (J i).exists_disk p b s t hr hp hq hb hc
  let B : Disks p b D (ι × ℂ) := ⟨R,fun i w => ((J i).label,w)⟩
  exact ⟨B,⟨⟨fun i => (J i).label,fun _ _ => rfl,fun i w hw => (hR i w hw).1⟩⟩,
    fun i w hw => (hR i w hw).2⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
