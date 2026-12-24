import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskSeparate

/-! Smooth compactly supported cutoffs measured in every position disk. -/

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

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D E : Disk p)

def bump : ContDiffBump (0 : ℂ) :=
  ⟨D.r / 4,D.r / 2,by linarith [D.pos],by linarith [D.pos]⟩

def pad : ContDiffBump (0 : ℂ) :=
  ⟨D.r * (2 / 3),D.r * (3 / 4),by linarith [D.pos],by linarith [D.pos]⟩

def small : Disk p where
  U := D.U
  affine := D.affine
  j := D.j
  immersion := D.immersion
  A := D.A
  c := D.c
  r := D.pad.rIn
  pos := D.pad.rIn_pos
  inside t ht := D.inside t (closedBall_subset_closedBall
    (show D.pad.rIn ≤ D.r by unfold pad; dsimp; linarith [D.pos]) ht)

theorem half_small : closedBall (0 : ℂ) D.bump.rOut ⊆ ball 0 D.small.r :=
  closedBall_subset_ball (by change D.r / 2 < D.r * (2 / 3); linarith [D.pos])

theorem small_lt : D.small.r < D.r := by
  change D.r * (2 / 3) < D.r
  linarith [D.pos]

theorem pad_lt : D.pad.rOut < D.r := by
  change D.r * (3 / 4) < D.r
  linarith [D.pos]

def inner (s : Point X) : Prop := ∃ t ∈ ball (0 : ℂ) D.r, D.point t = s

open Classical in
def cutoff (s : Point X) : ℝ := if h : D.inner s then D.bump h.choose else 0

theorem cutoff_point {t : ℂ} (ht : t ∈ ball (0 : ℂ) D.r) :
    D.cutoff (D.point t) = D.bump t := by
  have h : D.inner (D.point t) := ⟨t,ht,rfl⟩
  rw [cutoff,dite_eq_left h]
  exact congrArg D.bump (D.inj (ball_subset_closedBall h.choose_spec.1)
    (ball_subset_closedBall ht) h.choose_spec.2)

theorem cutoff_nonneg (s : Point X) : 0 ≤ D.cutoff s := by
  rw [cutoff]
  split
  · exact D.bump.nonneg
  exact le_rfl

theorem cutoff_support {s : Point X} (h : D.cutoff s ≠ 0) :
    ∃ t ∈ closedBall (0 : ℂ) D.bump.rOut, D.point t = s := by
  rw [cutoff] at h
  split at h
  · rename_i ht
    exact ⟨_,ball_subset_closedBall (D.bump.support_eq ▸
      (show ht.choose ∈ Function.support D.bump from h)),ht.choose_spec.2⟩
  exact (h rfl).elim

theorem cutoff_avoid [IsSeparated p] {x : ℂ} (hx : x ∈ ball (0 : ℂ) D.r)
    (h : ∀ t ∈ closedBall (0 : ℂ) E.bump.rOut, D.point x ≠ E.point t) :
    (E.cutoff ∘ D.point) =ᶠ[𝓝 x] 0 := by
  have hi : closedBall (0 : ℂ) E.bump.rOut ⊆ closedBall 0 E.r :=
    E.half_small.trans ((ball_subset_ball E.small_lt.le).trans ball_subset_closedBall)
  filter_upwards [D.avoid E (ball_subset_closedBall hx) (isCompact_closedBall _ _) hi h]
    with z hz
  by_contra hn
  obtain ⟨w,hw,he⟩ := E.cutoff_support hn
  exact hz w hw he.symm

theorem cutoff_smooth [IsSeparated p] {x : ℂ} (hx : x ∈ ball (0 : ℂ) D.r) :
    ContDiffAt ℝ ∞ (E.cutoff ∘ D.point) x := by
  by_cases h : x ∈ D.overlap E
  · apply (E.bump.contDiff.contDiffAt.comp x
      (((D.transfer_analytic E h).restrictScalars (𝕜 := ℝ)).contDiffAt)).congr_of_eventuallyEq
    filter_upwards [(D.overlap_open E).eventually_mem h] with z hz
    obtain ⟨ht,he⟩ := D.moves E hz
    exact (congrArg E.cutoff he).trans (E.cutoff_point ht)
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  exact D.cutoff_avoid E hx fun t ht he => h ⟨hx,t,ball_subset_ball E.small_lt.le
    (E.half_small ht),he⟩

end Disk


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
