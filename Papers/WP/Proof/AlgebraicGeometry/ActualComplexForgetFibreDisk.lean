import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterProperLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionClosedDisk

/-! Complex coordinate disks have a finite subcover on a proper target. -/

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

variable {X : Scheme.{0}} {p : X ⟶ k}

structure Disk (p : X ⟶ k) where
  U : Scheme.{0}
  affine : IsAffine U
  j : U ⟶ X
  immersion : IsOpenImmersion j
  A : LocalChart (j ≫ p) 1
  c : ℂ
  r : ℝ
  pos : 0 < r
  inside : ∀ t ∈ closedBall (0 : ℂ) r, (fun _ => c + t) ∈ A.domain

attribute [instance] Disk.affine Disk.immersion

namespace Disk

variable (D : Disk p)

def localPoint (z : ℂ) : Point D.U := D.A.point (fun _ => D.c + z)

def point (z : ℂ) : Point X := D.localPoint z ≫ D.j

def near (x : Point X) : Prop := ∃ z ∈ ball (0 : ℂ) (D.r / 4), D.point z = x

theorem ground_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.r) : D.point z ≫ p = 𝟙 _ :=
  (Category.assoc _ _ _).trans (D.A.ground_eq (D.inside _ hz))

theorem inj : Set.InjOn D.point (closedBall (0 : ℂ) D.r) := by
  intro x hx y hy h
  have e := D.A.injOn (D.inside _ hx) (D.inside _ hy) ((cancel_mono D.j).mp h)
  exact add_left_cancel (congrFun e 0)

theorem near_limit {I : Type} {l : Filter I} {a : I → Rational (D.j ≫ p)}
    (h : PointLimit (fun i => (a i).val) l (D.localPoint 0)) :
    ∀ᶠ i in l, D.near ((a i).val ≫ D.j) := by
  obtain ⟨ht,he⟩ := D.A.recovers_limit (D.inside 0 (mem_closedBall_self D.pos.le))
    h (Eventually.of_forall fun i => (a i).property)
  let b := fun i => D.A.read (a i).val
  have hd : Tendsto (fun i => b i 0 - D.c) l (𝓝 0) := by
    simpa using (tendsto_pi_nhds.mp ht 0).sub_const D.c
  have hr : 0 < D.r / 4 := by have := D.pos; positivity
  filter_upwards [hd.eventually (ball_mem_nhds (0 : ℂ) hr),he] with i hi hi'
  refine ⟨_,hi,?_⟩
  have e : (fun _ : Fin 1 => D.c + (b i 0 - D.c)) = b i := by
    funext j
    rw [Subsingleton.elim j 0,add_sub_cancel]
  exact congrArg (· ≫ D.j) ((congrArg D.A.point e).trans hi'.2.symm)

theorem finite_cover [IsProper p] (B : Rational p → Disk p)
    (h : ∀ x, (B x).point 0 = x.val) :
    ∃ s : Finset (Rational p), ∀ y : Rational p, ∃ x ∈ s, (B x).near y.val := by
  classical
  by_contra! hn
  choose a ha using hn
  let l := Ultrafilter.of (atTop : Filter (Finset (Rational p)))
  obtain ⟨x,hx⟩ := Ultra.limit l p a
  let D := B x
  obtain ⟨b,hb,he⟩ := hx D.U D.j (D.localPoint 0) (h x)
  have hm : ∀ᶠ s in (l : Filter (Finset (Rational p))), x ∈ s := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop ({x} : Finset (Rational p))] with s hs
    exact hs (Finset.mem_singleton_self _)
  obtain ⟨s,hs,h₁,h₂⟩ := (hm.and (he.and (D.near_limit hb))).exists
  rw [h₁] at h₂
  exact ha s x hs h₂

end Disk


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
