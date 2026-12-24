import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTracksShape
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneAssignedFormula

/-! A bijection to nearby labels suffices for the localized energy identity. -/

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

open Metric InnerProductSpace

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

variable {a' b' k₀ l : ℕ} {C' : StableMarkedCurveFamily k g n} {X' : Triple C'}
    {p q : Data X' k₀ l} {D : Cut C' 3 a'} {E : Cut C' 2 b'}
    {Y₀ : Plane.Cover (Fin S.size)} {H : Type} [AddCommGroup H] [Module ℝ H]
    {V : Plane.Tests Y₀ H} {Ω h : Fin S.size → ℂ → ℝ} {s s' t : H} {y : X} {P T : ℝ}

variable {J K}

theorem Shaped.formula
    (he : Shaped J K y P T (fun i => Y₀.weight i i) h (V.value t)) (ha : Apart A B)
    (hm : ∀ i, ContDiff ℝ ∞ (h i)) (hΩ : ∀ i, Ω i = dd (h i))
    (e₁ : Fin a' ≃ Fin a) (e₂ : Fin b' ≃ Fin b)
    (hc : ∀ j, AtValue (V.value (s - s') (L.index (e₁ j))) (J.root (e₁ j) y) (relative p q D j))
    (hd : ∀ j, AtValue (V.value (s - s') (M.index (e₂ j))) (K.root (e₂ j) y) (relative p q E j))
    (hj : ∀ j, ∀ z ∈ closedBall (J.root j y) P,
      HarmonicAt (V.value (s - s') (L.index j)) z)
    (hk : ∀ j, ∀ z ∈ closedBall (K.root j y) P,
      HarmonicAt (V.value (s - s') (M.index j)) z) :
    Nonempty (SlidingFormula V Ω p q D E s s' t) := by
  let U : Assigned true Y₀ h (V.value t) (V.value (s - s')) p q D :=
    ⟨e₁.toEmbedding.trans L.index,fun j => J.root (e₁ j) y,
      fun j => ⟨hc j,P,T,he.1 (e₁ j),hj (e₁ j)⟩⟩
  let W : Assigned false Y₀ h (V.value t) (V.value (s - s')) p q E :=
    ⟨e₂.toEmbedding.trans M.index,fun j => K.root (e₂ j) y,
      fun j => ⟨hd j,P,T,he.2.1 (e₂ j),hk (e₂ j)⟩⟩
  have hU : Set.range U.label = Set.range L.index := by
    apply Set.Subset.antisymm
    · rintro _ ⟨j,rfl⟩
      exact ⟨e₁ j,rfl⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨r,rfl⟩ := e₁.surjective j
    exact ⟨r,rfl⟩
  have hW : Set.range W.label = Set.range M.index := by
    apply Set.Subset.antisymm
    · rintro _ ⟨j,rfl⟩
      exact ⟨e₂ j,rfl⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨r,rfl⟩ := e₂.surjective j
    exact ⟨r,rfl⟩
  refine formula_of_assignments U W ?_ hm hΩ ?_
  · rw [hU,hW]
    exact Labels.apart ha
  rw [hU,hW]
  exact he.2.2

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
