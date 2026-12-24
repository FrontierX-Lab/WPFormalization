import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapAcross

/-! Transport compatible differential forms through the common relabelling atlas. -/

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
    [∀ i, LocallyOfFiniteType (Y i).ground] {P : Pieces Y d}
    (R : P.Pairs) (ha : StableMarkedFamilyOver.chartAtlas Y)
    (hr : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))

local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R

variable (w : (realDiagram R).forms k)

def movedValue (i : Index Y) (x : V) : OpenSmoothChartArrows.ModelForm V k := by
  classical
  exact if hx : x ∈ (D).chart i then
    let j := (across_exists R ha hr σ hx).choose
    let f := (across_exists R ha hr σ hx).choose_spec.choose
    (w.val j (f x)).compContinuousLinearMap (fderiv ℝ f x)
  else 0

theorem moved_read {i j : Index Y} {x : V} {f : V → V} (hx : x ∈ (D).chart i)
    (hf : Across R σ i j f x) :
    movedValue R ha hr σ w i x = (w.val j (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  rw [movedValue,dite_eq_left hx]
  exact across_consistent R σ w
    (across_exists R ha hr σ hx).choose_spec.choose_spec.self_of_nhds hf

theorem moved_smooth (i : Index Y) :
    ContDiffOn ℝ ∞ (movedValue R ha hr σ w i) ((D).chart i) := by
  intro x hx
  obtain ⟨j,f,hf⟩ := across_exists R ha hr σ hx
  obtain ⟨s,hs,ho,ht⟩ := mem_nhds_iff.mp (hf.and (((D).chartOpen _).eventually_mem hx))
  have hd : ContDiffOn ℝ ∞ f s := fun z hz => (hs hz).1.1.contDiffWithinAt
  have hm : Set.MapsTo f s ((D).chart j) := fun _ hz => (hs hz).1.2.1
  have hc := contDiffOn_alternating_pullback _ _
    ((w.property.1 j).comp hd hm) (hd.fderiv_of_isOpen ho (by simp))
  refine ((hc.congr ?_).contDiffAt (ho.mem_nhds ht)).contDiffWithinAt
  exact fun z hz => moved_read R ha hr σ w (hs hz).2 (hs hz).1

theorem moved_compatible (a : Arrow R) {x : V} (hx : x ∈ (D).overlap a) :
    movedValue R ha hr σ w a.i x =
      (movedValue R ha hr σ w a.j ((D).arrow a x)).compContinuousLinearMap
        (fderiv ℝ ((D).arrow a) x) := by
  have hy := (D).mapsTo a hx
  obtain ⟨j,f,hf⟩ := across_exists R ha hr σ hy
  have h := hf.self_of_nhds
  have hu := ((D).smooth a).contDiffAt (((D).overlapOpen _).mem_nhds hx)
  have he : Across R σ a.i j (f ∘ (D).arrow a) x := by
    refine ⟨h.1.comp x hu,h.2.1,?_⟩
    filter_upwards [((D).overlapOpen a).mem_nhds hx,hu.continuousAt.eventually h.2.2]
      with y h₁ h₂
    exact ⟨(rel_arrow a h₁).some ≫ h₂.some⟩
  rw [moved_read R ha hr σ w (i := a.i) ((D).overlapSub a hx) he,
    moved_read R ha hr σ w (i := a.j) hy h,
    fderiv_comp x (h.1.differentiableAt (by simp)) (hu.differentiableAt (by simp))]
  rfl

def moved : (D).forms k :=
  ⟨movedValue R ha hr σ w, moved_smooth R ha hr σ w,
    fun i x hx => by rw [movedValue, dite_eq_right hx],
    fun a _ hx => moved_compatible R ha hr σ w a hx⟩

theorem moved_germ {i j : Index Y} {x : V} {f : V → V} (hx : x ∈ (D).chart i)
    (hf : ∀ᶠ z in 𝓝 x, Across R σ i j f z) :
    (moved R ha hr σ w).val i =ᶠ[𝓝 x] fun z =>
      (w.val j (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
  filter_upwards [((D).chartOpen i).mem_nhds hx,hf] with z hz ht
  exact moved_read R ha hr σ w hz ht

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
