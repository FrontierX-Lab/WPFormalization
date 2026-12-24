import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapDisjoint

/-! Move one chart across the common relabelling atlas, with all labels tracked. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open Transfer

variable {d k : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d}
    (R : P.Pairs) (ha : StableMarkedFamilyOver.chartAtlas Y)
    (hr : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))

local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R
local notation "D₂" => realDiagram (Relabel.pairs σ R ha hr)
local notation "I₀" => Relabel.index σ false
local notation "I₁" => Relabel.index σ true


def Across (i j : Index Y) (f : V → V) (x : V) :=
  ContDiffAt ℝ ∞ f x ∧ f x ∈ (D).chart j ∧ ∀ᶠ z in 𝓝 x,
    Nonempty (P.curve i (c z) ⟶ relabelStableFamily (P.curve j (c (f z))) σ)

include ha hr in
theorem across_exists [∀ i, LocallyOfFiniteType (Y i).ground]
    {i : Index Y} {x : V} (hx : x ∈ (D).chart i) :
    ∃ (j : Index Y) (f : V → V), ∀ᶠ y in 𝓝 x, Across R σ i j f y := by
  let S := Relabel.pairs σ R ha hr
  obtain ⟨j,z,hz,h⟩ := (Relabel.full σ R ha hr true).cover ((I₀) i) (c x) hx
  let y := (c).symm z
  have he : c y = z := (c).apply_symm_apply _
  have hy : y ∈ (D).chart j := by
    change c y ∈ (P j).coordinates.domain
    rwa [he]
  have ht : Transfer.Rel (Relabel.charts σ P) ((I₀) i) ((I₁) j) x y := by
    rw [Transfer.Rel, he]
    exact h
  obtain ⟨a,hs,hj,hx',_⟩ := (real_overlap_iff S ((I₀) i) ((I₁) j)
    ⟨x,hx⟩ ⟨y,hy⟩).mp ht
  refine ⟨j,(D₂).arrow a,?_⟩
  filter_upwards [((D₂).overlapOpen _).mem_nhds hx'] with u hu
  refine ⟨((D₂).smooth a).contDiffAt (((D₂).overlapOpen _).mem_nhds hu),?_,?_⟩
  · have hb := (D₂).mapsTo a hu
    change _ ∈ (D₂).chart a.j at hb
    rw [hj] at hb
    exact hb
  filter_upwards [((D₂).overlapOpen _).mem_nhds hu] with v hv
  have hb := rel_arrow (R := S) a hv
  rw [hs,hj] at hb
  exact hb

theorem across_consistent {i j : Index Y} {x : V} {f : V → V}
    (w : (D).forms k) {j' : Index Y} {u : V → V}
    (hf : Across R σ i j f x) (hu : Across R σ i j' u x) :
    (w.val j (f x)).compContinuousLinearMap (fderiv ℝ f x) =
    (w.val j' (u x)).compContinuousLinearMap (fderiv ℝ u x) := by
  apply Transfer.transfer R w hf.1 hu.1 hf.2.1 hu.2.1
  filter_upwards [hf.2.2,hu.2.2] with z hz hz'
  exact ⟨(Relabel.hom σ _ _).symm (inv hz.some ≫ hz'.some)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
