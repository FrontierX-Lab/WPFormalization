import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSeparatedDisk

/-! A finite family of disks adapted to the closed flat region. -/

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

namespace System

theorem exists_separated (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)
    (C : StableMarkedCurveFamily k g n) [Smooth C.prestable.projection]
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    {M : Set (Point C.prestable.curve)} (hM : M.Finite)
    (ho : ∀ i, IsClosed (K i))
    (hf : ∀ i y, y ∈ (Q i).coordinates.domain → y ∈ K i → ∀ᶠ w in 𝓝 y, F.FibreFlat m i w)
    (ha : ∀ B : Patch F C, B.disk.point 0 ∈ M → B.a 0 ∉ K B.i) :
    ∃ S : System F C, S.Isolates M ∧ ∀ i, (S.patch i).SeparatedDisk m K M := by
  classical
  let _ := C.prestable.proper
  choose b hb using Patch.exists_at hr F C he hY hZ
  choose f hf using fun x => (b x).separate_region m K hM ho hf ha
  have h (x) : (f x).disk.point 0 = x.val := (hf x).1.trans (hb x)
  obtain ⟨s,hs⟩ := Disk.finite_cover (fun x => (f x).disk) h
  let E := (Fintype.equivFin s).symm
  refine ⟨⟨_,fun i => f (E i),?_,?_⟩,
    fun i => (hf (E i)).2.1,fun i => (hf (E i)).2.2⟩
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
