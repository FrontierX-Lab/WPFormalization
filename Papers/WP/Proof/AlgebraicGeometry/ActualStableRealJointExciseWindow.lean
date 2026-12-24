import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExciseFrequent

/-! Lift uniform two-reading bounds on the orbit support to the fibre disks. -/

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

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

local notation "base" => StableMarkedFamilyOver.family (P.family j)
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}


open MeasureTheory

open Passage

theorem orbit_window_bound (F : Projection (stableSystem hr) Q P) (E : Passage.Excision F m)
    (hw : x ∈ W.domain) (hg : Evaluation.GeometricSolution (C₀) (W.solution x hw))
    {c : ℝ} (L : Set Q.Orbits)
    (hK : ∀ i y (hy : y ∈ (Q i).coordinates.domain),
       y ∈ E.K i ↔ Q.orbit ⟨i, y, hy⟩ ∈ closure L)
    (hB : ∀ u ∈ E.support, ∀ᶠ t in 𝓝 u, OrbitBound F R j he hY hZ m W False c t x)
    (hB' : ∀ u ∈ E.support ∩ closure L,
      ∀ᶠ t in 𝓝 u, OrbitBound F R j he hY hZ m W True c t x) :
    WindowBound R hx he hY hZ m F E hw (c + 1) := by
  intro T hT hM B h₁ p hp s hs hq v q J hv i z hz ht
  let D := T.patch i
  let u := Q.orbit ⟨D.i, D.a z, D.lands z⟩
  have hu : u ∈ E.support := E.orbit_support _ (D.lands _) ht
  have hnear : ∀ᶠ t in 𝓝 u,
      OrbitBound F R j he hY hZ m W (D.a z ∈ E.K D.i) c t x := by
    by_cases hk : D.a z ∈ E.K D.i
    · rw [eq_true hk]
      exact hB' u ⟨hu,(hK _ _ (D.lands _)).mp hk⟩
    rw [eq_false hk]
    exact hB u hu
  obtain ⟨O,ho,hO,hm⟩ := mem_nhds_iff.mp hnear
  have hactive := D.smooth.continuous.continuousAt.eventually (orbit_eventually hO (D.lands z) hm)
  have hpair : ∀ᶠ w in 𝓝 z, w ∈ closedBall (0 : ℂ) (T.disk i).r → w ≠ 0 →
      BoundedPair (D.a z ∈ E.K D.i) c (J.value v i (D.a w)) (J.value q i (D.a w)) := by
    filter_upwards [hactive] with w hw' h hw₀
    obtain ⟨hy,hm'⟩ := hw'
    apply ho hm' D.i (D.a w) hy rfl
      (eqToHom (congrArg (P.curve (F.onIndex D.i)) (D.projects w h)) ≫ D.u)
    exact ⟨hx,hw,inferInstance,T,hM,B,h₁,p,hp,s,hs,hq,v,q,hv,i,w,h,hw₀,
      by rw [← D.position w h]; rfl,rfl,rfl⟩
  simp only [FourEquations,forward_id,RingHom.id_apply] at hv
  obtain ⟨e₁,e₂,e₃,e₄⟩ := hv
  obtain ⟨C,hC,hc₁,hc₂,hL,_⟩ := hg.pair
  have hi : T.Isolates (Evaluation.locus (W.solution x hw).norm.data) :=
    fun j w hw' ha => hT j w hw' (Or.inl (Or.inl (Or.inl ha)))
  have hj : T.Isolates (Evaluation.locus C) := by
    rw [hL]
    intro j w hw' ha
    apply hT j w hw'
    exact ha.elim (fun h => Or.inl (Or.inl (Or.inr h))) (fun h => Or.inl (Or.inr h))
  apply paired_guards (T.disk i).pos hz hpair
  · exact J.under_frequently v _ ⟨e₁,e₂⟩ (Evaluation.SimplePair.realized hg) hi hz (lt_add_one _)
  exact J.under_frequently q C ⟨e₃.trans hc₁.symm,e₄.trans hc₂.symm⟩ hC hj hz (lt_add_one _)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
