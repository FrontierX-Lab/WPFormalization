import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCenter

/-! A finite system of genuine patches can isolate any prescribed finite
set of points in addition to the original markings. -/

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

theorem Patch.shrink_finite (D : Patch F C) (hM : M.Finite) :
    ∃ B : Patch F C, B.disk.point 0 = D.disk.point 0 ∧
      ∀ t ∈ closedBall (0 : ℂ) B.disk.r, B.disk.point t ∈ M → t = 0 := by
  let _ : Finite M := hM.to_subtype
  have he : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ s : M, D.disk.point t = s.val → t = 0 := by
    apply eventually_all.mpr
    intro s
    by_cases h : ∃ t ∈ closedBall (0 : ℂ) D.disk.r, D.disk.point t = s.val
    · obtain ⟨t,ht,hs⟩ := h
      by_cases hz : t = 0
      · filter_upwards [closedBall_mem_nhds (0 : ℂ) D.disk.pos] with y hy h'
        exact (D.disk.inj hy ht (h'.trans hs.symm)).trans hz
      filter_upwards [closedBall_mem_nhds (0 : ℂ) D.disk.pos,
        isOpen_ne_fun continuous_id continuous_const |>.eventually_mem (Ne.symm hz)] with y hy hn h'
      exact (hn (D.disk.inj hy ht (h'.trans hs.symm))).elim
    filter_upwards [closedBall_mem_nhds (0 : ℂ) D.disk.pos] with y hy h'
    exact (h ⟨y,hy,h'⟩).elim
  have hs : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ closedBall 0 D.disk.r := closedBall_mem_nhds _ D.disk.pos
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (hs.and he)
  let B : Disk C.prestable.projection := {D.disk with
    r := r, pos := hr, inside := fun t ht => D.disk.inside t (h ht).1}
  refine ⟨{
    disk := B, i := D.i, x := D.x, u := D.u, a := D.a, b := D.b
    smooth := D.smooth, lands := D.lands
    analytic := fun t ht => D.analytic t (h ht).1
    inverse := fun t ht => D.inverse t (h ht).1
    projects := fun t ht => D.projects t (h ht).1
    position := fun t ht => D.position t (h ht).1
    isolated := fun t ht => D.isolated t (h ht).1
    read := fun t ht => D.read t (h ht).1
    covers := fun t ht => D.covers t (h ht).1 }, rfl, ?_⟩
  intro t ht hM'
  exact (h ht).2 ⟨D.disk.point t,hM'⟩ rfl

namespace System

def Isolates (S : System F C) (M : Set (Point C.prestable.curve)) : Prop :=
  ∀ i t, t ∈ closedBall (0 : ℂ) (S.disk i).r → (S.disk i).point t ∈ M → t = 0

theorem exists_isolating (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (C : StableMarkedCurveFamily k g n) [Smooth C.prestable.projection]
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {M : Set (Point C.prestable.curve)} (hM : M.Finite) :
    ∃ S : System F C, S.Isolates M := by
  classical
  let _ := C.prestable.proper
  choose b hb using Patch.exists_at hr F C he hY hZ
  choose f hf using fun x => (b x).shrink_finite hM
  have h (x) : (f x).disk.point 0 = x.val := (hf x).1.trans (hb x)
  obtain ⟨s,hs⟩ := Disk.finite_cover (fun x => (f x).disk) h
  let E := (Fintype.equivFin s).symm
  refine ⟨⟨_,fun i => f (E i),?_,?_⟩, fun i => (hf (E i)).2⟩
  · intro x
    obtain ⟨y,hy,hy'⟩ := hs x
    obtain ⟨i,hi⟩ := E.surjective ⟨y,hy⟩
    exact ⟨i,by rw [hi]; exact hy'⟩
  intro i j heq
  apply E.injective
  apply Subtype.ext
  apply Subtype.ext
  exact (h (E i)).symm.trans (heq.trans (h (E j)))

end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
