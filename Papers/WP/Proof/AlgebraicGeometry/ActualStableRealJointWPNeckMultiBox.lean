import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNAdapted

/-! A normal crossings polydisc has connected smooth part. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Set Metric Function
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale Pieces Physical
namespace Drop.Cycles

variable {d : ℕ}

def puncturedBox (B : Finset (Fin d)) (r : ℝ) : Set (Model d) :=
  {z | z ∈ ball 0 r ∧ ∀ j ∈ B, z j ≠ 0}

theorem box_open (B : Finset (Fin d)) (r : ℝ) : IsOpen (puncturedBox B r) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : ∀ᶠ z in 𝓝 x, ∀ j, j ∈ B → z j ≠ 0 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ B
    · exact ((continuous_apply j).continuousAt.eventually_ne (hx.2 j hj)).mono
        fun _ hh _ => hh
    exact Eventually.of_forall fun _ h' => (hj h').elim
  exact (isOpen_ball.eventually_mem hx.1).and h

theorem box_connected (B : Finset (Fin d)) {r : ℝ} (hr : 0 < r) :
    IsConnected (puncturedBox B r) := by
  have hp : 0 < r / 2 := by positivity
  have hm (z : Model d) : z ∈ ball 0 r ↔ ∀ i, ‖z i‖ < r := by
    rw [mem_ball,dist_zero_right,pi_norm_lt_iff hr]
  refine ⟨⟨fun _ => ((r / 2 : ℝ) : ℂ), (hm _).mpr ?_,?_⟩,?_⟩
  · intro i
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact half_lt_self hr
  · exact fun _ _ => Complex.ofReal_ne_zero.mpr hp.ne'
  let f : Model d → Model d := fun z i => if i ∈ B then Complex.exp (z i) else z i
  let A := fun i : Fin d => {z : Model d | ‖f z i‖ < r}
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ B
    · simpa only [f,hi,ite_true,comp_def] using
        Complex.continuous_exp.comp (continuous_apply i)
    simpa only [f,hi,ite_false] using (continuous_apply i : Continuous (fun z : Model d => z i))
  have ha (i) : Convex ℝ (A i) := by
    let p : Model d →ₗ[ℝ] ℂ := LinearMap.proj i
    by_cases hi : i ∈ B
    · have he : A i = (Complex.reCLM.toLinearMap.comp p) ⁻¹' Iio (Real.log r) := by
        ext z
        simp [A,f,hi,Complex.norm_exp,Real.lt_log_iff_exp_lt hr,p]
      rw [he]
      exact (convex_Iio _).linear_preimage _
    have he : A i = p ⁻¹' ball 0 r := by
      ext z
      simp [A,f,hi,p,mem_ball]
    rw [he]
    exact (convex_ball _ _).linear_preimage _
  have he : puncturedBox B r = f '' (⋂ i, A i) := by
    ext z
    constructor
    · intro hz
      let u := fun i => if i ∈ B then Complex.log (z i) else z i
      have h : f u = z := by
        funext i
        by_cases hi : i ∈ B
        · simp [f,u,hi,Complex.exp_log (hz.2 i hi)]
        simp [f,u,hi]
      refine ⟨u,mem_iInter.mpr fun i => ?_,h⟩
      change ‖f u i‖ < r
      rw [h]
      exact (hm z).mp hz.1 i
    rintro ⟨w,hw,rfl⟩
    exact ⟨(hm _).mpr (fun i => mem_iInter.mp hw i),
      fun i hi => by simp [f,hi,Complex.exp_ne_zero]⟩
  rw [he]
  exact (convex_iInter ha).isPreconnected.image f hf.continuousOn

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
