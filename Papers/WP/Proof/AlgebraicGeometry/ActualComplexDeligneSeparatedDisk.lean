import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneShrinkInside

/-! Use only flat disks or disks avoiding the designated region. -/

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


variable {M : Set (Point C.prestable.curve)}

variable {V : Q.Pairs} [∀ i, LocallyOfFiniteType (Z i).ground]
    (m : Hermitian.Metric (line V 0)) (K : Index Z → Set (Model e))

def Patch.SeparatedDisk (D : Patch F C) (M : Set (Point C.prestable.curve)) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) D.disk.r, D.a z ∉ K D.i) ∨
    (D.disk.point 0 ∉ M ∧ ∀ z ∈ closedBall (0 : ℂ) D.disk.r, F.FibreFlat m D.i (D.a z))

theorem Patch.separate_region (D : Patch F C) (hM : M.Finite)
    (ho : ∀ i, IsClosed (K i))
    (hf : ∀ i y, y ∈ (Q i).coordinates.domain → y ∈ K i → ∀ᶠ w in 𝓝 y, F.FibreFlat m i w)
    (ha : ∀ B : Patch F C, B.disk.point 0 ∈ M → B.a 0 ∉ K B.i) :
    ∃ B : Patch F C, B.disk.point 0 = D.disk.point 0 ∧
      (∀ t ∈ closedBall (0 : ℂ) B.disk.r, B.disk.point t ∈ M → t = 0) ∧
      B.SeparatedDisk m K M := by
  obtain ⟨E,he,hi⟩ := D.shrink_finite hM
  by_cases hk : E.a 0 ∈ K E.i
  · obtain ⟨B,hb,hl,hu⟩ := E.shrink_inside hi (F.FibreFlat m) (hf E.i _ (E.lands _) hk)
    exact ⟨B,hb.trans he,hl,Or.inr ⟨by rw [hb];exact fun h => ha E h hk,hu⟩⟩
  obtain ⟨B,hb,hl,hu⟩ := E.shrink_inside hi (fun i y => y ∉ K i)
    ((ho _).isOpen_compl.eventually_mem hk)
  exact ⟨B,hb.trans he,hl,Or.inl hu⟩

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
