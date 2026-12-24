import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBranchNear
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDiskTracks

/-! The paired embeddings of the two split divisors mark the signed factors in each chart. -/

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

open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Plane
variable {a b : ℕ} {S : System F C} {A : Cut C 3 a} {B : Cut C 2 b}
    {L : Labels S A} {M : Labels S B}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    {u v : Fin S.size → X × ℂ → ℂ} (J : Tracks L x u) (K : Tracks M x v)
    {m : Fin S.size → X × ℂ → ℝ}

local notation "R" i => Disk.r (Disk.small (S.disk i))

theorem Labels.apart (h : Apart A B) :
    Disjoint (Set.range L.index) (Set.range M.index) :=
  Set.disjoint_left.mpr fun i hi hj =>
    Set.disjoint_left.mp (Evaluation.support_disjoint hr (by decide) h)
      ((L.range i).mpr hi) ((M.range i).mpr hj)

theorem Tracks.positive (i : Fin a) :
    ∀ᶠ y in 𝓝 x, Divided true (u (L.index i)) (v (L.index i))
      (J.factor i) (v (L.index i)) (J.root i) y (R (L.index i)) := by
  filter_upwards [J.equation i] with y hy z hz
  exact ⟨hy.2 z hz,rfl⟩

theorem Tracks.negative (j : Fin b) :
    ∀ᶠ y in 𝓝 x, Divided false (u (M.index j)) (v (M.index j))
      (u (M.index j)) (K.factor j) (K.root j) y (R (M.index j)) := by
  filter_upwards [K.equation j] with y hy z hz
  exact ⟨rfl,hy.2 z hz⟩

def Shaped (J : Tracks L x u) (K : Tracks M x v) (y : X) (P T : ℝ)
    (w h f : Fin S.size → ℂ → ℝ) : Prop :=
  (∀ j, Branch true (w (L.index j)) (h (L.index j)) (f (L.index j)) (J.root j y) P T) ∧
  (∀ j, Branch false (w (M.index j)) (h (M.index j)) (f (M.index j)) (K.root j y) P T) ∧
  ∀ i, i ∉ Set.range L.index → i ∉ Set.range M.index →
    ∀ z ∈ tsupport (w i), ReadsUnit (h i) (f i) z

omit [NormedSpace ℂ X] in
theorem finite_cutoffs {ι : Type} [Finite ι]
    {H : ι → X → (ℝ → ℝ) → Prop}
    (he : ∀ i, ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ φ, Retains φ B → H i y φ) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 x, ∀ φ, Retains φ B → ∀ i, H i y φ := by
  choose r hr using he
  obtain ⟨b,hb⟩ := (Set.finite_range r).bddAbove
  refine ⟨b,?_⟩
  filter_upwards [eventually_all.mpr hr] with y hy φ hφ i
  exact hy i φ (hφ.mono (hb (Set.mem_range_self i)))

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
