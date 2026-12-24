import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMarkedPair
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeComplement

/-! All special points of a stable fibre form a finite set with relative analytic models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

def Special (s : Point S) :=
  {x : Point F.prestable.curve // x ≫ p = s ∧
    (x o ∉ (p).smoothLocus ∨ ∃ i, x = s ≫ F.prestable.marks i)}

theorem finite_special (s : Point S) : Finite (Special F s) := by
  let _ := finite_nodes F s
  let f : Nodes F s ⊕ Fin n → Point F.prestable.curve :=
    Sum.elim (fun u => u.val ≫ SmoothingDensity.inc F) (fun i => s ≫ F.prestable.marks i)
  let h : Special F s → Point F.prestable.curve := Subtype.val
  have hh : Set.range h ⊆ Set.range f := by
    rintro _ ⟨⟨x,hx,hs⟩,rfl⟩
    rcases hs with hn | ⟨i,hi⟩
    · have he : Set.range x ⊆ Set.range (SmoothingDensity.inc F) := by
        rw [SmoothingDensity.inc_range]
        rintro _ ⟨y,rfl⟩
        rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
        exact hn
      obtain ⟨u,hu⟩ := Forget.Fibre.Bridge.closed_lift (r := SmoothingDensity.inc F) x he
      have h₀ : u ≫ SmoothingDensity.projection F = s := by
        rw [SmoothingDensity.projection,← Category.assoc,hu,hx]
      exact ⟨Sum.inl ⟨u,h₀⟩,hu⟩
    exact ⟨Sum.inr i,hi.symm⟩
  let _ : Finite (Set.range h) := ((Set.finite_range f).subset hh).to_subtype
  exact Finite.of_injective (Set.rangeFactorization h)
    (fun _ _ hu => Subtype.ext (congrArg (fun x : Set.range h => x.val) hu))

structure ModelAt (x : Point F.prestable.curve) where
  W : Scheme.{0}
  [affine : IsAffine W]
  j : W ⟶ F.prestable.curve
  [immersion : IsOpenImmersion j]
  m : Point W
  center : m ≫ j = x
  pair : LocalPair F j m

theorem special_model [IsAffine S] [IsLocallyNoetherian S] (s : Point S) (x : Special F s) :
    Nonempty (ModelAt F x.val) := by
  obtain ⟨x,hx,hs⟩ := x
  rcases hs with hn | ⟨i,hi⟩
  · obtain ⟨B,j,hj,b,hb⟩ := Scheme.exists_Spec_apply_eq (x o)
    obtain ⟨m,hm,hm'⟩ := actualEtale_lift_algebraicallyClosedPoint j x b hb
    obtain ⟨A⟩ := nodal_model F j m (by rwa [hm',hb])
    exact ⟨⟨_,j,m,hm,A⟩⟩
  have hh : x o ∈ (p).smoothLocus := by rw [hi]; exact mark_regular F i (s o)
  obtain ⟨B,R,j,m,N,v,hj,hN,hv,hm,he,hp⟩ := line_open F x hh
  have ht : m ≫ j = (m ≫ j ≫ p) ≫ F.prestable.marks i := by
    rw [← Category.assoc m,hm,hx,hi]
  obtain ⟨A⟩ := marked_pair F j m i ht N v he
  exact ⟨⟨_,j,m,hm,A⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
