import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalRelativeChartAssembly
import Mathlib.Data.Finset.Piecewise

/-! The fixed original spectator lengths determine the local outer
lengths. Real spectator twists do not change the local marking class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Function MeasureTheory

namespace WP.V5.BoundaryRelabelProposal

/-- Full independence of spectator time follows from one-cuff
independence at each of the finitely many original spectator slots. -/
theorem invariant_under_finset_single_coordinate_updates
    {I Y : Type*} [Fintype I] [DecidableEq I] (f : (I → ℝ) → Y)
    (h : ∀ x i t, f (Function.update x i t) = f x) (x y : I → ℝ) :
    f x = f y := by
  have hF (F : Finset I) : f (F.piecewise y x) = f x := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      have he : (insert i F).piecewise y x = Function.update (F.piecewise y x) i (y i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · by_cases hjF : j ∈ F <;> simp [Finset.piecewise, hj, hjF]
      rw [he,h,ih]
  have he : f y = f x := by simpa only [Finset.piecewise_univ] using hF Finset.univ
  exact he.symm

section Assembly
variable {S B V W T : Type*} [MeasurableSpace S] [MeasurableSpace B]
  [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace T]

private def relativeSignedShear (c : S × V → ℝ) (hc : Measurable c) (ε : ℝ) (hε : ε ≠ 0) :
    S × (V × ℝ) ≃ᵐ S × (V × ℝ) where
  toFun p := (p.1,(p.2.1,ε*p.2.2+c (p.1,p.2.1)))
  invFun p := (p.1,(p.2.1,(p.2.2-c (p.1,p.2.1))/ε))
  left_inv p := by
    dsimp only
    rw [add_sub_cancel_right,mul_comm ε, mul_div_cancel_right₀ _ hε]
  right_inv p := by
    dsimp only
    rw [mul_comm ε,div_mul_cancel₀ _ hε,sub_add_cancel]
  measurable_toFun := measurable_fst.prodMk (measurable_snd.fst.prodMk
    ((measurable_const.mul measurable_snd.snd).add
      (hc.comp (measurable_fst.prodMk measurable_snd.fst))))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.fst.prodMk
    ((measurable_snd.snd.sub (hc.comp (measurable_fst.prodMk measurable_snd.fst))).div_const ε))

/-- A changed local joint chart becomes a whole ambient coordinate
measurable equivalence while recording the old spectator twists. The new
spectator normalizations are a distinct application of the new twist action. -/
def assembleRelativeLocalChart
    (ell : S → B) (hEll : Measurable ell)
    (localChange : B × (V × ℝ) ≃ᵐ B × (W × ℝ))
    (hLocal : ∀ b v, (localChange (b,v)).1 = b)
    (c : S × V → ℝ) (hc : Measurable c) (ε : ℝ) (hε : ε ≠ 0) :
    (S × (V × ℝ)) × T ≃ᵐ (S × (W × ℝ)) × T :=
  ((relativeSignedShear c hc ε hε).trans (relativeChartAlongBase ell hEll localChange hLocal)).prodCongr
    (MeasurableEquiv.refl T)

theorem assembleRelativeLocalChart_apply
    (ell : S → B) (hEll : Measurable ell)
    (localChange : B × (V × ℝ) ≃ᵐ B × (W × ℝ))
    (hLocal : ∀ b v, (localChange (b,v)).1 = b)
    (c : S × V → ℝ) (hc : Measurable c) (ε : ℝ) (hε : ε ≠ 0)
    (s : S) (v : V) (u : ℝ) (t : T) :
    assembleRelativeLocalChart ell hEll localChange hLocal c hc ε hε ((s,(v,u)),t) =
      ((s,(localChange (ell s,(v,ε*u+c (s,v)))).2),t) := rfl

/-- A local twist coordinate that sees exactly the old waist speed
and no spectator twist is a measurable origin shift depending on lengths. -/
theorem relative_twist_coordinate_is_length_shear {I : Type*} [Fintype I] [DecidableEq I]
    (τ : (S × (V × ℝ)) × (I → ℝ) → ℝ) (hτ : Measurable τ) (ε : ℝ)
    (hWaist : ∀ s v t (q : I → ℝ) d, τ ((s,(v,t+d)),q) = τ ((s,(v,t)),q)+ε*d)
    (hSpectator : ∀ s v t (q : I → ℝ) (i : I) d,
      τ ((s,(v,t)),Function.update q i d) = τ ((s,(v,t)),q)) :
    ∃ c : S × V → ℝ, Measurable c ∧
      ∀ s v t (q : I → ℝ), τ ((s,(v,t)),q) = ε*t+c (s,v) := by
  let c (p : S × V) := τ ((p.1,(p.2,0)),fun _ => 0)
  have hC : Measurable c := hτ.comp
    ((measurable_fst.prodMk (measurable_snd.prodMk measurable_const)).prodMk measurable_const)
  refine ⟨c,hC,fun s v t q => ?_⟩
  have hSpect := invariant_under_finset_single_coordinate_updates
    (fun x => τ ((s,(v,t)),x)) (fun x i d => hSpectator s v t x i d) q (fun _ => 0)
  have hw := hWaist s v 0 (fun _ => 0) t
  rw [zero_add] at hw
  rw [hSpect,hw,add_comm]

end Assembly

#print axioms invariant_under_finset_single_coordinate_updates
#print axioms assembleRelativeLocalChart
#print axioms assembleRelativeLocalChart_apply
#print axioms relative_twist_coordinate_is_length_shear

end WP.V5.BoundaryRelabelProposal
