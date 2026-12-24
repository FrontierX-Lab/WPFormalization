import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibrePatchExists

/-! A finite system of coordinate patches with a single centre at each marking. -/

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

structure System (F : Projection (stableSystem hr) Q P) (C : StableMarkedCurveFamily k g n) where
  size : ℕ
  patch : Fin size → Patch F C
  covers : ∀ x : Rational C.prestable.projection, ∃ i, (patch i).disk.near x.val
  distinct : Function.Injective (fun i => (patch i).disk.point 0)

namespace System

theorem exists_at (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (C : StableMarkedCurveFamily k g n) [Smooth C.prestable.projection]
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z) : Nonempty (System F C) := by
  classical
  let _ := C.prestable.proper
  choose f hf using Patch.exists_at hr F C he hY hZ
  obtain ⟨s,hs⟩ := Disk.finite_cover (fun x => (f x).disk) hf
  let E := (Fintype.equivFin s).symm
  refine ⟨⟨_,fun i => f (E i),?_,?_⟩⟩
  · intro x
    obtain ⟨y,hy,h⟩ := hs x
    obtain ⟨i,hi⟩ := E.surjective ⟨y,hy⟩
    exact ⟨i,by rw [hi]; exact h⟩
  intro i j h
  apply E.injective
  apply Subtype.ext
  apply Subtype.ext
  exact (hf (E i)).symm.trans (h.trans (hf (E j)))

theorem centre (S : System F C) (s : Fin n) :
    ∃ i, (S.patch i).disk.point 0 = C.prestable.marks s ∧
      ∀ j z, z ∈ closedBall (0 : ℂ) (S.patch j).disk.r →
      (S.patch j).disk.point z = C.prestable.marks s → j = i ∧ z = 0 := by
  obtain ⟨i,z,hz,he⟩ := S.covers ⟨C.prestable.marks s,C.prestable.section_eq s⟩
  have hr : (S.patch i).disk.r / 4 ≤ (S.patch i).disk.r :=
    div_le_self (S.patch i).disk.pos.le (by norm_num)
  have h := (S.patch i).isolated _ (ball_subset_closedBall (ball_subset_ball hr hz)) s he
  subst z
  refine ⟨i,he,?_⟩
  intro j z hz h
  have ht := (S.patch j).isolated z hz s h
  subst z
  exact ⟨S.distinct (h.trans he.symm),rfl⟩

end System


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
