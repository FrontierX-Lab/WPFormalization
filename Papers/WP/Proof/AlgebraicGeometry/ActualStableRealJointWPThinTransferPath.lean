import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferJet

/-! Local inwards chart maps and their action on compatible forms. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

variable {g n d k : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y}
local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R


variable {f h : RealModel d → RealModel d} {x : RealModel d}


variable {Q : Pieces Y d} {S : Q.Pairs}
local notation "U" => realDiagram S
local notation "W" => OpenSmoothChartArrows.ModelForm (RealModel d)

def Rel (P : Pieces Y d) (i j : Index Y) (x y : RealModel d) :=
  Nonempty (P.curve i (complexify d x) ⟶ P.curve j (complexify d y))

def Path (R : P.Pairs) (i j : Index Y) (f : RealModel d → RealModel d) (x : RealModel d) :=
  ContDiffAt ℝ ∞ f x ∧ f x ∈ (realDiagram R).chart j ∧
    ∀ᶠ z in 𝓝 x, Rel P i j z (f z)

structure Inside (R : P.Pairs) (S : Q.Pairs) : Prop where
  sub : ∀ i, (realDiagram R).chart i ⊆ (realDiagram S).chart i
  same : ∀ i z, P.curve i z = Q.curve i z
  atlas : StableMarkedFamilyOver.chartAtlas Y
  finite : ∀ i, LocallyOfFiniteType (Y i).ground

theorem rel_arrow [∀ i, LocallyOfFiniteType (Y i).ground] (a : Arrow R)
    (hx : x ∈ (D).overlap a) :
    Rel P a.i a.j x ((D).arrow a x) :=
  (real_overlap_iff R a.i a.j ⟨x,(D).overlapSub a hx⟩
    ⟨_,(D).mapsTo a hx⟩).mpr ⟨a,rfl,rfl,hx,rfl⟩

variable (H : Inside R S)
include H

theorem arrow_same (a : Arrow S) (hx : x ∈ (U).overlap a) :
    Rel P a.i a.j x ((U).arrow a x) := by
  let _ := H.finite
  rw [Rel,H.same,H.same]
  exact rel_arrow a hx

theorem path_to (hx : x ∈ (U).chart i) :
    ∃ (j : Index Y) (f : RealModel d → RealModel d), ∀ᶠ y in 𝓝 x, Path R i j f y := by
  let _ := H.finite
  obtain ⟨j,y,hy⟩ := real_covers R H.atlas (Q.curve i ((c) x))
  have ht : y.val ∈ (U).chart j := H.sub j y.property
  have hr : Rel Q i j x y.val := by
    rw [Rel,← H.same j]
    exact hy
  obtain ⟨a,ha,hb,hz,he⟩ := (real_overlap_iff S i j ⟨x,hx⟩ ⟨y.val,ht⟩).mp hr
  have hm : (U).arrow a x ∈ (D).chart j := by
    change (U).arrow a x = y.val at he
    exact he.symm ▸ y.property
  refine ⟨j,(U).arrow a,?_⟩
  have hc := (((U).smooth a).contDiffAt (((U).overlapOpen _).mem_nhds hz)).continuousAt
  filter_upwards [((U).overlapOpen _).mem_nhds hz,hc.eventually
    (((D).chartOpen j).eventually_mem hm)] with t ht' ht''
  refine ⟨((U).smooth a).contDiffAt (((U).overlapOpen _).mem_nhds ht'),ht'',?_⟩
  filter_upwards [((U).overlapOpen _).mem_nhds ht'] with u hu
  rw [← ha,← hb]
  exact arrow_same H a hu

omit H in
theorem path_consistent (w : (D).forms k) {l : Index Y}
    (hf : Path R i j f x) (hh : Path R i l h x) :
    (w.val j (f x)).compContinuousLinearMap (fderiv ℝ f x) =
    (w.val l (h x)).compContinuousLinearMap (fderiv ℝ h x) := by
  apply transfer R w hf.1 hh.1 hf.2.1 hh.2.1
  filter_upwards [hf.2.2,hh.2.2] with z hz hz'
  exact ⟨inv hz.some ≫ hz'.some⟩

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
