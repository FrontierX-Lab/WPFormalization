import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferPath

/-! Extend a compatible form to the large chart domains without changing the atlas. -/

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


variable (H : Inside R S) (w : (realDiagram R).forms k)

def value (i : Index Y) (x : RealModel d) : (W) k := by
  classical
  exact if hx : x ∈ (U).chart i then
    let j := (path_to H hx).choose
    let h := (path_to H hx).choose_spec.choose
    (w.val j (h x)).compContinuousLinearMap (fderiv ℝ h x)
  else 0

theorem value_read (hx : x ∈ (U).chart i) (hf : Path R i j f x) :
    value H w i x = (w.val j (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  classical
  rw [value,dite_eq_left hx]
  exact path_consistent w (path_to H hx).choose_spec.choose_spec.self_of_nhds hf

theorem value_inside (hx : x ∈ (D).chart i) : value H w i x = w.val i x := by
  have ht : Path R i i id x :=
    ⟨contDiffAt_id,hx,Eventually.of_forall fun _ => ⟨𝟙 _⟩⟩
  rw [value_read H w (H.sub _ hx) ht,fderiv_id]
  rfl

theorem value_smooth (i : Index Y) : ContDiffOn ℝ ∞ (value H w i) ((U).chart i) := by
  intro x hx
  obtain ⟨j,u,hu⟩ := path_to H hx
  obtain ⟨s,hs,ho,hx'⟩ := mem_nhds_iff.mp (hu.and (((U).chartOpen _).eventually_mem hx))
  have huf : ContDiffOn ℝ ∞ u s := fun z hz => (hs hz).1.1.contDiffWithinAt
  have hmap : Set.MapsTo u s ((D).chart j) := fun _ hz => (hs hz).1.2.1
  have hpull := contDiffOn_alternating_pullback _ _
    ((w.property.1 j).comp huf hmap) (huf.fderiv_of_isOpen ho (by simp))
  refine ((hpull.congr ?_).contDiffAt (ho.mem_nhds hx')).contDiffWithinAt
  intro z hz
  exact value_read H w (hs hz).2 (hs hz).1

theorem value_compatible (a : Arrow S) (hx : x ∈ (U).overlap a) :
    value H w a.i x = (value H w a.j ((U).arrow a x)).compContinuousLinearMap
      (fderiv ℝ ((U).arrow a) x) := by
  have hz := (U).mapsTo a hx
  obtain ⟨j,u,hu⟩ := path_to H hz
  have hh := hu.self_of_nhds
  have ha := ((U).smooth a).contDiffAt (((U).overlapOpen a).mem_nhds hx)
  have hp : Path R a.i j (u ∘ (U).arrow a) x := by
    refine ⟨hh.1.comp x ha,hh.2.1,?_⟩
    filter_upwards [((U).overlapOpen a).mem_nhds hx,ha.continuousAt.eventually hh.2.2]
      with y hy hy'
    exact ⟨(arrow_same H a hy).some ≫ hy'.some⟩
  rw [value_read (i := a.i) H w ((U).overlapSub a hx) hp,
    value_read (i := a.j) H w hz hh,
    fderiv_comp x (hh.1.differentiableAt (by simp)) (ha.differentiableAt (by simp))]
  rfl

def extend : (U).forms k :=
  ⟨value H w,value_smooth H w,fun i x hx => by
    classical
    rw [value,dite_eq_right hx],fun a _ hx => value_compatible H w a hx⟩


theorem smooth_pull_at (hx : x ∈ (U).chart i)
    (hp : ∀ᶠ y in 𝓝 x, Path R i j f y) :
    extDeriv ((extend H w).val i) x =
      (extDeriv (w.val j) (f x)).compContinuousLinearMap (fderiv ℝ f x) := by
  have he : (extend H w).val i =ᶠ[𝓝 x] fun z =>
      (w.val j (f z)).compContinuousLinearMap (fderiv ℝ f z) := by
    filter_upwards [((U).chartOpen i).mem_nhds hx,hp] with z hz hp'
    exact value_read H w hz hp'
  rw [he.extDeriv_eq]
  have hh := hp.self_of_nhds
  have hm := (D).smoothAt w j hh.2.1
  exact extDeriv_pullback (hm.differentiableAt (by simp)) hh.1 (by simp)

theorem closed (h : (D).differential k w = 0) : (U).differential k (extend H w) = 0 := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ (U).chart i
  · obtain ⟨j,u,hu⟩ := path_to H hx
    have hz := congrFun (congrFun (congrArg Subtype.val h) j) (u x)
    change ((D).chart j).indicator (extDeriv (w.val j)) (u x) = 0 at hz
    rw [Set.indicator_of_mem hu.self_of_nhds.2.1] at hz
    change ((U).chart i).indicator _ x = 0
    rw [Set.indicator_of_mem hx,smooth_pull_at H w hx hu,hz]
    exact map_zero (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ u x))
  exact ((U).differential k (extend H w)).property.2.1 i x hx

def close (H : Inside R S) (w : (realDiagram R).closedForms k) :
    (realDiagram S).closedForms k := ⟨extend H w.val,closed H w.val w.property⟩

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
