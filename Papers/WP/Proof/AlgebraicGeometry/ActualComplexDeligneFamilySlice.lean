import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTotalTransition

/-! Holomorphic transfers between disks on the same nearby fibre. -/

noncomputable section
set_option autoImplicit false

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


namespace System

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

structure FamilySlice (P : Pieces Y d) (j : Index Y) (y : Model d) where
  H : Model d × ℂ → Point (P.family j).family.prestable.curve
  inv : Point (P.family j).family.prestable.curve → Model d × ℂ
  radius : ℝ
  germ : ∀ z ∈ ball (0 : ℂ) radius, FamilyGerm (P := P) (j := j) H inv (y,z)

namespace FamilySlice

variable {y : Model d} (D E : FamilySlice P j y)

def point (z : ℂ) := D.H (y,z)

def overlap : Set ℂ := {z | z ∈ ball (0 : ℂ) D.radius ∧
  ∃ t ∈ ball (0 : ℂ) E.radius, D.point z = E.point t}

def transfer (z : ℂ) : ℂ := (E.inv (D.point z)).2

theorem transfer_eq {z t : ℂ} (ht : t ∈ ball (0 : ℂ) E.radius) (h : D.point z = E.point t) :
    D.transfer E z = t := by
  have hi : E.inv (E.point t) = (y,t) := (E.germ t ht).2.1.eq_of_nhds
  rw [transfer,h,hi]

theorem moves {z : ℂ} (hz : z ∈ D.overlap E) :
    D.transfer E z ∈ ball (0 : ℂ) E.radius ∧ D.point z = E.point (D.transfer E z) := by
  obtain ⟨_,t,ht,h⟩ := hz
  rw [D.transfer_eq E ht h]
  exact ⟨ht,h⟩

theorem holomorphic {z : ℂ} (hz : z ∈ D.overlap E) :
    AnalyticAt ℂ (D.transfer E) z ∧ ∀ᶠ w in 𝓝 z, D.point w = E.point (D.transfer E w) := by
  obtain ⟨hz,t,ht,h⟩ := hz
  obtain ⟨ha,_,hb⟩ := (D.germ z hz).transition (E.germ t ht) h
  have hi : AnalyticAt ℂ (fun w : ℂ => (y,w)) z := analyticAt_const.prod analyticAt_id
  refine ⟨analyticAt_snd.comp (ha.comp hi),?_⟩
  filter_upwards [hi.continuousAt.eventually hb] with w hw
  have h₀ : (E.inv ∘ D.H) (y,w) = (y,D.transfer E w) := Prod.ext hw.2 rfl
  exact hw.1.symm.trans (congrArg E.H h₀)

theorem overlap_open : IsOpen (D.overlap E) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨ha,hb⟩ := D.holomorphic E hz
  filter_upwards [isOpen_ball.eventually_mem hz.1,hb,
    ha.continuousAt.eventually (isOpen_ball.eventually_mem (D.moves E hz).1)] with w hw he ht
  exact ⟨hw,D.transfer E w,ht,he⟩

theorem reverse {z : ℂ} (hz : z ∈ D.overlap E) :
    D.transfer E z ∈ E.overlap D ∧ E.transfer D (D.transfer E z) = z := by
  obtain ⟨ht,he⟩ := D.moves E hz
  exact ⟨⟨ht,z,hz.1,he.symm⟩,E.transfer_eq D hz.1 he.symm⟩

def change : OpenPartialHomeomorph ℂ ℂ where
  toFun := D.transfer E
  invFun := E.transfer D
  source := D.overlap E
  target := E.overlap D
  map_source' _ h := (D.reverse E h).1
  map_target' _ h := (E.reverse D h).1
  left_inv' _ h := (D.reverse E h).2
  right_inv' _ h := (E.reverse D h).2
  open_source := D.overlap_open E
  open_target := E.overlap_open D
  continuousOn_toFun _ h := (D.holomorphic E h).1.continuousAt.continuousWithinAt
  continuousOn_invFun _ h := (E.holomorphic D h).1.continuousAt.continuousWithinAt

theorem jacobian {z : ℂ} (hz : z ∈ (D.change E).source) :
    (fderiv ℝ (D.change E) z).det ≠ 0 := by
  let f := D.change E
  have hh : ⇑f.symm ∘ f =ᶠ[𝓝 z] id := f.eventually_left_inverse hz
  have hf : DifferentiableAt ℝ f z :=
    (D.holomorphic E hz).1.differentiableAt.restrictScalars ℝ
  have hg : DifferentiableAt ℝ f.symm (f z) :=
    (E.holomorphic D (f.map_source hz)).1.differentiableAt.restrictScalars ℝ
  have he := hh.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hg hf,fderiv_id] at he
  have hdet : (fderiv ℝ f.symm (f z)).det * (fderiv ℝ f z).det = 1 := by
    rw [← LinearMap.det_comp]
    change ((fderiv ℝ f.symm (f z)).comp (fderiv ℝ f z)).det = 1
    rw [he]
    exact LinearMap.det_id
  exact right_ne_zero_of_mul_eq_one hdet

end FamilySlice

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
