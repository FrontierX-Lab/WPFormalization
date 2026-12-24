import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeAssembly
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNearStep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFixedCup

/-! Replacing the varying index sets by one finite sum without dropping isotropy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

def route (a : Fin 10 → U.Sheets i z) : List (Model d → Group4) :=
  [(U.step i z (a 0) (a 1)).gauge.frame,
   (U.step i z (a 1) (a 2)).gauge.frame,
   (U.step i z (a 2) (a 3)).gauge.frame,
   (U.step i z (a 3) (a 4)).gauge.frame,
   (U.step i z (a 4) (a 5)).gauge.frame,
   (U.step i z (a 5) (a 6)).gauge.frame,
   (U.step i z (a 6) (a 7)).gauge.frame,
   (U.step i z (a 7) (a 8)).gauge.frame,
   (U.step i z (a 8) (a 9)).gauge.frame]

theorem route_length (a : Fin 10 → U.Sheets i z) : (U.route i z a).length = 9 := rfl

def frozen (c : ℂ) (a : Fin 10 → U.Sheets i z) (v : Model d) :
    Model d [⋀^Fin 18]→L[ℝ] ℝ :=
  U.weight i z (a 0) v • realTop c
    (fun j : Fin 9 => fderiv ℝ (U.weight i z (a j.succ)) v)
    (fixedNinth (U.route i z a) (U.route_length i z a) v)

theorem frozen_zero (c : ℂ) (a : Fin 10 → U.Sheets i z) (k : Fin 10) (v : Model d)
    (h : U.weight i z (a k) =ᶠ[𝓝 v] fun _ => 0) :
    U.frozen i z c a v = 0 := by
  cases k using Fin.cases with
  | zero => rw [frozen,h.eq_of_nhds,zero_smul]
  | succ j =>
    have hj : fderiv ℝ (U.weight i z (a j.succ)) v = 0 := by
      rw [h.fderiv_eq,fderiv_const_apply]
    rw [frozen,← weightTop_apply]
    apply smul_eq_zero_of_right
    exact (weightTop c _).map_coord_zero j hj

variable (y : (P i).coordinates.domain) (e : U.Sheets i y ↪ U.Sheets i z)

theorem route_eq (a : Fin 10 → U.Sheets i y)
    (hg : ∀ b b', (U.step i y b b').gauge.frame =ᶠ[𝓝 y.val]
      (U.step i z (e b) (e b')).gauge.frame) :
    U.sheetForm i y a =
      fixedNinth (U.route i z (e ∘ a)) (U.route_length i z (e ∘ a)) y.val := by
  apply Subtype.ext
  rw [sheetForm_val,cochain,traceNine]
  symm
  apply fixedNinth_eq_cup
  refine .cons (hg (a 0) (a 1)).symm ?_
  refine .cons (hg (a 1) (a 2)).symm ?_
  refine .cons (hg (a 2) (a 3)).symm ?_
  refine .cons (hg (a 3) (a 4)).symm ?_
  refine .cons (hg (a 4) (a 5)).symm ?_
  refine .cons (hg (a 5) (a 6)).symm ?_
  refine .cons (hg (a 6) (a 7)).symm ?_
  refine .cons (hg (a 7) (a 8)).symm ?_
  refine .cons (hg (a 8) (a 9)).symm ?_
  exact .nil

theorem sumTop_local (c : ℂ) :
    let _ := U.sheetsFintype i z
    ∀ᶠ y in 𝓝 z, U.sumTop i y c =
      ∑ b : Fin 10 → U.Sheets i z, U.frozen i z c b y.val := by
  let _ := U.sheetsFintype i z
  dsimp only
  filter_upwards [U.nearby i z] with v hv
  obtain ⟨σ,hw,hm,hg⟩ := hv
  let _ := U.sheetsFintype i v
  apply Fintype.sum_of_injective (fun a => σ ∘ a)
    (fun _ _ h => funext fun k => σ.injective (congrFun h k))
  · intro b hb
    have hk : ∃ k, b k ∉ Set.range σ := by
      by_contra! h
      choose a ha using h
      exact hb ⟨a,funext ha⟩
    obtain ⟨k,hk⟩ := hk
    exact U.frozen_zero i z c b k _ (hm _ hk)
  · intro a
    have hd : U.dweights i v a =
        fun j : Fin 9 => fderiv ℝ (U.weight i z ((σ ∘ a) j.succ)) v.val :=
      funext fun j => (hw (a j.succ)).fderiv_eq
    rw [pieceTop,hd,(hw (a 0)).eq_of_nhds,U.route_eq i z v σ a hg]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
