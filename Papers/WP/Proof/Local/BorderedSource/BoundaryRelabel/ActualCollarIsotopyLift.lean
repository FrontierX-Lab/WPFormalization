import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingLift
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! The identity-normalized lift of a collar isotopy of the actual
quotient commutes with the same group, and keeps exact lifted angular
paths, including the full real phase. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2150000

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "Q" => WP.Geometry.HyperbolicModel.OrbitSurface Γ
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ

/-- Lift a genuine quotient isotopy with a fixed basepoint to the
identity-normalized continuous plane isotopy and literal deck action. -/
theorem original_SL_quotient_isotopy_lift
    (H : unitInterval → Q ≃ₜ Q)
    (hCont : Continuous fun p : unitInterval × Q => H p.1 p.2)
    (hZero : ∀ y : Q, H 0 y = y)
    (x : ℍ) (hFix : ∀ t, H t (π x) = π x) :
    ∃ F : unitInterval → ℍ ≃ₜ ℍ,
      Continuous (fun p : unitInterval × ℍ => F p.1 p.2) ∧
      (∀ z, F 0 z = z) ∧ (∀ t, F t x = x) ∧
      (∀ t z, π (F t z) = H t (π z)) ∧
      ∀ t (a : Γ) z, F t (a • z) = a • F t z := by
  let _ : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let _ : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let p := WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap Γ
  let A : C(unitInterval × ℍ,Q) :=
    ⟨fun w => H w.1 (π w.2),hCont.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
  obtain ⟨U,⟨hU₀,hComp⟩,_⟩ := p.existsUnique_continuousMap_lifts A
    ((0 : unitInterval),x) x (hZero (π x)).symm
  have hπ (t : unitInterval) (z : ℍ) : π (U (t,z)) = H t (π z) :=
    congrFun hComp (t,z)
  have hB : (fun z : ℍ => U (0,z)) = id := by
    have hC : π ∘ (fun z : ℍ => U (0,z)) = π ∘ id :=
      funext fun z => (hπ 0 z).trans (hZero (π z))
    exact p.eq_of_comp_eq (U.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_id hC x hU₀
  have hX : (fun t : unitInterval => U (t,x)) = fun _ => x := by
    have hC : π ∘ (fun t : unitInterval => U (t,x)) = π ∘ (fun _ => x) :=
      funext fun t => (hπ t x).trans (hFix t)
    exact p.eq_of_comp_eq (U.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const hC 0 hU₀
  have hDeck (a : Γ) :
      (fun w : unitInterval × ℍ => U (w.1,a • w.2)) = fun w => a • U w := by
    have hC : π ∘ (fun w : unitInterval × ℍ => U (w.1,a • w.2)) =
        π ∘ (fun w : unitInterval × ℍ => a • U w) := by
      funext w
      change π (U (w.1,a • w.2)) = π (a • U w)
      rw [hπ,WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul,
        WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul,hπ]
    have hAt : U (0,a • x) = a • U (0,x) := by
      rw [congrFun hB (a • x),hU₀]
      rfl
    exact p.eq_of_comp_eq
      (U.continuous.comp (continuous_fst.prodMk ((continuous_const_smul a).comp continuous_snd)))
      ((continuous_const_smul a).comp U.continuous) hC (0,x) hAt
  have hL (t : unitInterval) : ∃ f : ℍ ≃ₜ ℍ, ∀ z, f z = U (t,z) := by
    obtain ⟨f,_e,hfx,hfπ,_⟩ :=
      original_SL_quotients_homeomorph_lift Γ Γ (H t) x x (hFix t).symm
    have hC : π ∘ f = π ∘ (fun z : ℍ => U (t,z)) :=
      funext fun z => (hfπ z).trans (hπ t z).symm
    have he := p.eq_of_comp_eq f.continuous
      (U.continuous.comp (continuous_const.prodMk continuous_id)) hC x
      (hfx.trans (congrFun hX t).symm)
    exact ⟨f,congrFun he⟩
  choose F hF using hL
  refine ⟨F,?_,fun z => (hF 0 z).trans (congrFun hB z),
    fun t => (hF t x).trans (congrFun hX t),fun t z => ?_,fun t a z => ?_⟩
  · have he : (fun p : unitInterval × ℍ => F p.1 p.2) = U :=
      funext fun p => hF p.1 p.2
    exact he.symm ▸ U.continuous
  · rw [hF,hπ]
  · rw [hF,hF]
    exact congrFun (hDeck a) (t,z)

/-- A prescribed continuous angular path downstairs determines its full
upstairs lift once the original endpoint is fixed. -/
theorem original_SL_lifted_isotopy_axis_path
    (F : unitInterval → ℍ ≃ₜ ℍ)
    (hF : Continuous fun p : unitInterval × ℍ => F p.1 p.2)
    (hZero : ∀ z, F 0 z = z)
    (axis : ℝ → ℍ) (hAxis : Continuous axis) (u s : ℝ)
    (hPhase : ∀ t : unitInterval, π (F t (axis s)) = π (axis (s + t.val*u))) :
    ∀ t : unitInterval, F t (axis s) = axis (s + t.val*u) := by
  let p := WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap Γ
  have hC : π ∘ (fun t => F t (axis s)) = π ∘ (fun t : unitInterval => axis (s + t.val*u)) :=
    funext hPhase
  have he := p.eq_of_comp_eq (hF.comp (continuous_id.prodMk continuous_const))
    (hAxis.comp (continuous_const.add (continuous_subtype_val.mul continuous_const)))
    hC 0 (by simp [hZero])
  exact congrFun he

#print axioms original_SL_quotient_isotopy_lift
#print axioms original_SL_lifted_isotopy_axis_path

end WP.V5.Local.BorderedSource
