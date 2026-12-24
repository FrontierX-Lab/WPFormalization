import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskSimple

/-! A finite system of coordinate patches with prescribed centres and arbitrary local conditions. -/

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


namespace Patch

variable (B : Patch F C)

def trim (r : ℝ) (h : 0 < r) (l : r ≤ B.disk.r) : Patch F C where
  disk := {B.disk with
    r := r
    pos := h
    inside := fun t ht =>
      B.disk.inside t (closedBall_subset_closedBall l ht)}
  i := B.i
  x := B.x
  u := B.u
  a := B.a
  b := B.b
  smooth := B.smooth
  lands := B.lands
  analytic := fun t ht => B.analytic t (closedBall_subset_closedBall l ht)
  inverse := fun t ht => B.inverse t (closedBall_subset_closedBall l ht)
  projects := fun t ht => B.projects t (closedBall_subset_closedBall l ht)
  position := fun t ht => B.position t (closedBall_subset_closedBall l ht)
  isolated := fun t ht => B.isolated t (closedBall_subset_closedBall l ht)
  read := fun t ht => B.read t (closedBall_subset_closedBall l ht)
  covers := fun t ht => B.covers t (closedBall_subset_closedBall l ht)

def protects {ι : Type} (p : ι → Point C.prestable.curve) : Prop :=
  ∀ t ∈ closedBall (0 : ℂ) B.disk.r, ∀ i, B.disk.point t = p i → t = 0

theorem trim_for {ι : Type} [Finite ι] (p : ι → Point C.prestable.curve)
    {T : Patch F C → Prop}
    (hT : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ h l, T (B.trim r h l)) :
    ∃ D : Patch F C, D.disk.point 0 = B.disk.point 0 ∧ D.protects p ∧ T D := by
  have hs : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i, B.disk.point t = p i → t = 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h : B.disk.point 0 = p i
    · filter_upwards [closedBall_mem_nhds (0 : ℂ) B.disk.pos] with t ht he
      exact B.disk.inj ht (mem_closedBall_self B.disk.pos.le) (he.trans h.symm)
    by_cases hy : ∃ y ∈ closedBall (0 : ℂ) B.disk.r, B.disk.point y = p i
    · obtain ⟨y,hy,he⟩ := hy
      have h₀ : (0 : ℂ) ≠ y := by rintro rfl; exact h he
      filter_upwards [closedBall_mem_nhds (0 : ℂ) B.disk.pos,
        isOpen_ne_fun continuous_id (continuous_const (y := y)) |>.eventually_mem h₀]
        with t ht hn ha
      exact (hn (B.disk.inj ht hy (ha.trans he.symm))).elim
    filter_upwards [closedBall_mem_nhds (0 : ℂ) B.disk.pos] with t ht ha
    exact (hy ⟨t,ht,ha⟩).elim
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (hT.and (gt_mem_nhds B.disk.pos))
  obtain ⟨s,hs',hl⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let a := min (r / 2) s
  have hp : 0 < a := lt_min (half_pos hr) hs'
  have ha : a ∈ ball (0 : ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg hp.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  refine ⟨B.trim a hp (hb ha).2.le,rfl,?_,(hb ha).1 _ _⟩
  exact fun t ht => hl (closedBall_subset_closedBall (min_le_right _ _) ht)

end Patch

namespace System

theorem choose_on {ι : Type} [Finite ι] (p : ι → Point C.prestable.curve)
    [Smooth C.prestable.projection] (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (T : Patch F C → Prop)
    (hT : ∀ B : Patch F C, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ h l, T (B.trim r h l)) :
    ∃ S : System F C, ∀ i, (S.patch i).protects p ∧ T (S.patch i) := by
  classical
  let _ := C.prestable.proper
  have ha : ∀ x : Rational C.prestable.projection, ∃ D : Patch F C,
      D.disk.point 0 = x.val ∧ D.protects p ∧ T D := by
    intro x
    obtain ⟨B,hb⟩ := Patch.exists_at hr F C he hY hZ x
    obtain ⟨D,hd,hx⟩ := B.trim_for p (hT B)
    exact ⟨D,hd.trans hb,hx⟩
  choose f hf hg using ha
  obtain ⟨s,hs⟩ := Disk.finite_cover (fun x => (f x).disk) hf
  let E := (Fintype.equivFin s).symm
  refine ⟨⟨_,fun i => f (E i),?_,?_⟩,fun i => hg (E i)⟩
  · intro x
    obtain ⟨y,hy,h⟩ := hs x
    obtain ⟨i,hi⟩ := E.surjective ⟨y,hy⟩
    exact ⟨i,by rw [hi]; exact h⟩
  intro i j h
  apply E.injective
  apply Subtype.ext
  apply Subtype.ext
  exact (hf (E i)).symm.trans (h.trans (hf (E j)))

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
