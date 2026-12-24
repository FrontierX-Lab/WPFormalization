import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskIsolatedWeight

/-! Each zero of the prescribed divisor labels exactly one disk with full weight. -/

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

structure Labels (S : System F C) (A : Cut C a b) where
  place : ∀ i, Evaluation.Place A i
  index : Fin b ↪ Fin S.size
  centre : ∀ i, (S.disk (index i)).point 0 = (place i).point
  range : ∀ r, (S.disk r).point 0 ∈ Evaluation.support A ↔ r ∈ Set.range index
  weight : ∀ i, S.weight (index i) (index i) =ᶠ[𝓝 (0 : ℂ)] 1

theorem labels_of_isolates (X : Triple C) (ha : 0 < a) (h : Good A)
    (hg : Evaluation.Geometric A) (hu : S.Isolates (Evaluation.support A)) :
    Nonempty (Labels S A) := by
  let B (i) : Evaluation.Place A i := Classical.choice (Evaluation.place hr h i)
  have hm (i) : (B i).point ∈ Evaluation.support A := ⟨i,B i,rfl⟩
  choose f hf using fun i => hu.centre (hm i) (B i).section_eq
  have hi : Function.Injective f := by
    intro i j hij
    exact Evaluation.point_injective B hr h ((hf i).1.symm.trans
      ((congrArg (fun r => (S.disk r).point 0) hij).trans (hf j).1))
  refine ⟨⟨B,⟨f,hi⟩,fun i => (hf i).1,?_,?_⟩⟩
  · intro r
    rw [Evaluation.support_eq B X hr h ha hg]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,S.distinct ((hf i).1.trans hi)⟩
    rintro ⟨i,rfl⟩
    exact ⟨i,(hf i).1.symm⟩
  · intro i
    exact hu.weight ((hf i).1.symm ▸ hm i)

end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
