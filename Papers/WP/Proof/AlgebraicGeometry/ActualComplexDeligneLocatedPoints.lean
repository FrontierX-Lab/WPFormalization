import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskIsolatedWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEvaluationCentres

/-! Realize all evaluations of each of the ten comparison cuts in isolated
charts of a single actual system on the target fibre. -/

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

namespace Evaluation

open Deligne.Split Deligne.Split.Vanishing ArbitraryLogarithmic

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {g n k l d u v : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {a : F ≅ G} {c w : ℂ} {P : Resolved x k l c} {Q : Resolved y k l w}

open Forget.Fibre Forget Clutch.Contract StableMarkedFamilyOver
open FibreIntegral Metric

variable {r e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {hr : 2 < 2 * g + n} {V : Pieces Y r} {U : Pieces Z e}
    {π : Projection (stableSystem hr) U V}
variable {D : Cut F d u} {S : System π F}
local notation "dom" => Split.W (Split.opens F)
local notation "frame" => actualStableLogarithmicFiniteFrames_arbitraryBase F

structure Location (S : System π F) (D : Cut F d u) (i : Fin u) where
  place : Place D i
  label : Fin S.size
  centre : (S.disk label).point 0 = place.point
  frameIndex : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size
  inside : ⊤ ≤ place.point ⁻¹ᵁ dom frameIndex
  full : S.weight label label =ᶠ[𝓝 (0 : ℂ)] 1
  unique : ∀ j z, z ∈ closedBall (0 : ℂ) (S.disk j).r →
    (S.disk j).point z = place.point → j = label ∧ z = 0

theorem location (h : Good D) (hs : S.Isolates (support D)) (i : Fin u) :
    Nonempty (Location S D i) := by
  obtain ⟨A⟩ := place hr h i
  obtain ⟨j,hj⟩ := A.has_frame
  have ha : A.point ∈ support D := ⟨i,A,rfl⟩
  obtain ⟨m,hm,hu⟩ := hs.centre ha A.section_eq
  exact ⟨⟨A,m,hm,j,hj,hs.weight (hm.symm ▸ ha),hu⟩⟩

theorem Location.factor {i : Fin u} (L : Location S D i)
    (hd : 0 < d) (hg : Geometric D) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
      ∀ z, coeff (S.disk L.label) L.frameIndex D z = z * v z :=
  L.place.factor _ hd hg L.centre L.inside

theorem Location.injective (L : ∀ i, Location S D i) (h : Good D) :
    Function.Injective (fun i => (L i).label) := by
  intro i j he
  apply point_injective (fun t => (L t).place) hr h
  exact (L i).centre.symm.trans ((congrArg (fun t => (S.disk t).point 0) he).trans
    (L j).centre)

theorem located (hr : 2 < 2 * g + n) (π : Projection (stableSystem hr) U V)
    (he : e = r + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth G.prestable.projection] (a : F ≅ G)
    (hp : GeometricSolution F P) (hq : GeometricSolution G Q) :
    ∃ (b : Normalized.Comparison P Q a) (S : System π G), Aligned b ∧ S.Isolates (sites b) := by
  obtain ⟨b,hb⟩ := aligned a hr hp hq
  obtain ⟨S,hS⟩ := System.exists_isolating hr π G he hY hZ hb.finite
  exact ⟨b,S,hb,hS⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
