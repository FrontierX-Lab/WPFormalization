import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDiskLabels
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMovingDisk

/-! Finitely many analytic branches account for every zero on neighbouring disks. -/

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

open Deligne Deligne.Symbol Moving
variable {S : System F C} {a b : ℕ} {A : Cut C a b}

open Division
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {f : Fin S.size → X × ℂ → ℂ} {L : Labels S A}

structure Tracks (L : Labels S A) (x : X) (f : Fin S.size → X × ℂ → ℂ) where
  root : Fin b → X → ℂ
  factor : Fin b → X × ℂ → ℂ
  analytic : ∀ i, AnalyticAt ℂ (root i) x
  origin : ∀ i, root i x = 0
  unit : ∀ i, UnitNear (factor i) x (S.disk (L.index i)).small.r
  equation : ∀ i, ∀ᶠ y in 𝓝 x, root i y ∈ ball (0 : ℂ) (S.disk (L.index i)).small.r ∧
    ∀ z ∈ closedBall (0 : ℂ) (S.disk (L.index i)).small.r,
      f (L.index i) (y, z) = (z - root i y) * factor i (y, z)
  outside : ∀ r, r ∉ Set.range L.index → UnitNear (f r) x (S.disk r).small.r

theorem Labels.tracks (L : Labels S A) (h : ∀ r,
    ((S.disk r).point 0 ∈ Evaluation.support A ∧ RootNear (f r) x (S.disk r).small.r) ∨
    ((S.disk r).point 0 ∉ Evaluation.support A ∧ UnitNear (f r) x (S.disk r).small.r)) :
    Nonempty (Tracks L x f) := by
  have h₁ (i : Fin b) : RootNear (f (L.index i)) x (S.disk (L.index i)).small.r :=
    ((h _).resolve_right fun he => he.1 ((L.range _).mpr ⟨i,rfl⟩)).2
  unfold RootNear at h₁
  choose q c hq hx hc he using h₁
  exact ⟨⟨q,c,hq,hx,hc,he,fun r hr =>
    ((h r).resolve_left fun hu => hr ((L.range r).mp hu.1)).2⟩⟩

theorem Tracks.zeros (M : Tracks L x f) :
    ∀ᶠ y in 𝓝 x, ∀ r z, z ∈ closedBall (0 : ℂ) (S.disk r).small.r →
      (f r (y,z) = 0 ↔ ∃ i, L.index i = r ∧ M.root i y = z) := by
  apply eventually_all.mpr
  intro r
  by_cases h : r ∈ Set.range L.index
  · obtain ⟨i,rfl⟩ := h
    filter_upwards [M.equation i,M.unit i] with y he hu z hz
    rw [he.2 _ hz,mul_eq_zero_iff_right (hu _ hz).2,sub_eq_zero]
    constructor
    · exact fun he => ⟨i,rfl,he.symm⟩
    rintro ⟨j,hj,hz'⟩
    obtain rfl := L.index.injective hj
    exact hz'.symm
  filter_upwards [M.outside r h] with y hu z hz
  exact iff_of_false (hu _ hz).2 (fun ⟨i,hi,_⟩ => h ⟨i,hi⟩)

end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
