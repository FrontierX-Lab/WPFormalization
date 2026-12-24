import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshScalarZero
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphAdjunction

/-! Readout of the fresh derivative on the graph over an actual atlas fibre. -/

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

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

namespace Graph

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {i : Index Z}
    {x : Model d} {C : StableMarkedCurveFamily k g n}
    {u : P.curve (F.onIndex i) x ⟶ C}
    {R : Type} [CommRing R] {m : aff R ⟶ (F i).chart.W} {b : aff R ⟶ k}
    (G : Graph F i u m b)



abbrev location : aff R ⟶ C.prestable.curve :=
  G.s ≫ pullback.fst C.prestable.projection b

abbrev tested : Prop :=
  letI := reduced_piece Q i
  IsIso (conormalMap (mark hr (Q.family i)) G.s G.f (m ≫ (F i).chart.span.left) G.square)

variable [Smooth C.prestable.projection] (H : G.tested)

def comparison (H : G.tested) :
    letI := reduced_piece Q i
    (Pbk (m ≫ (F i).chart.span.left)).obj (conormal (mark hr (Q.family i))) ≅
      (Pbk G.location).obj (K C) := by
  let _ := reduced_piece Q i
  let _ : IsIso (conormalMap (mark hr (Q.family i)) G.s G.f (m ≫ (F i).chart.span.left)
      G.square) := H
  exact asIso (conormalMap (mark hr (Q.family i)) G.s G.f (m ≫ (F i).chart.span.left)
    G.square) ≪≫ graphAdjunction C b G.s G.sec

def coeff (H : G.tested) (r : C.prestable.curve)
    (h : ⊤ ≤ G.location ⁻¹ᵁ ((atlas C) r).originalOpen) : Γ(aff R,⊤) :=
  letI := reduced_piece Q i
  letI := separated C
  Omega.read (atlas C) r G.location h (Omega.value (change hr ((Q i).frames 0))
    (G.comparison H))

theorem coeff_zero (r : C.prestable.curve) (h : ⊤ ≤ G.location ⁻¹ᵁ ((atlas C) r).originalOpen)
    {U : Scheme.{0}} (a : U ⟶ aff R) :
    letI := reduced_piece Q i
    a.appTop (G.coeff H r h) = 0 ↔ critical (drop hr (Q.family i))
      (a ≫ m ≫ (F i).chart.span.left) := by
  let _ := reduced_piece Q i
  let _ := separated C
  rw [coeff,Omega.read,Derivative.pullback_zero_iff,Functor.map_comp]
  let E := Omega.frame (atlas C) r G.location h
  rw [← cancel_epi ((Pbk a).map E.hom),comp_zero,← Functor.map_comp_assoc]
  rw [show E.hom ≫ _ = _ from E.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp,
    Omega.value_zero]
  exact change_zero (A := Q.family i) hr ((Q i).frames 0) (a ≫ m ≫ (F i).chart.span.left)

end Graph

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
