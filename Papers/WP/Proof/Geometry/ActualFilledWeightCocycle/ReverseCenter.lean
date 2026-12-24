import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.CrossWeight
import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.AnalyticAtlas

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledCapWeight
open Set Filter IsManifold
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff

lemma reverse_transition_norm_product (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f g : OpenPartialHomeomorph (FilledPoint Γ) ℂ)
    (hf : f ∈ atlas ℂ (FilledPoint Γ)) (hg : g ∈ atlas ℂ (FilledPoint Γ))
    (z : ℂ) (hz : z ∈ (g.symm.trans f).source) :
    ‖deriv (f.symm.trans g) ((g.symm.trans f) z)‖^2 * ‖deriv (g.symm.trans f) z‖^2 = 1 := by
  let u := f.symm.trans g
  let v := g.symm.trans f
  change z ∈ g.target ∧ g.symm z ∈ f.source at hz
  have hv : z ∈ v.source := hz
  have hu : v z ∈ u.source := by
    change f (g.symm z) ∈ f.target ∧ f.symm (f (g.symm z)) ∈ g.source
    exact ⟨f.map_source hz.2,by rw [f.left_inv hz.2];exact g.map_target hz.1⟩
  have hdu : DifferentiableAt ℂ u (v z) :=
    ((filled_transition Γ f g hf hg).differentiableOn (by simp) _ hu).differentiableAt (u.open_source.mem_nhds hu)
  have hdv : DifferentiableAt ℂ v z :=
    ((filled_transition Γ g f hg hf).differentiableOn (by simp) _ hv).differentiableAt (v.open_source.mem_nhds hv)
  have heq : (fun t : ℂ => u (v t)) =ᶠ[𝓝 z] (fun t => t) := by
    filter_upwards [v.open_source.mem_nhds hv] with t ht
    change t ∈ g.target ∧ g.symm t ∈ f.source at ht
    change g (f.symm (f (g.symm t))) = t
    rw [f.left_inv ht.2,g.right_inv ht.1]
  have hprod : deriv u (v z)*deriv v z = 1 :=
    ((hdu.hasDerivAt.comp z hdv.hasDerivAt).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_id z)
  have hn := congrArg (fun a : ℂ => ‖a‖^2) hprod
  simpa only [norm_mul,mul_pow,norm_one,one_pow] using hn

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The reverse actual cocycle is proved by the genuine inverse chart
chain rule, not assumed or licensed as a symmetry field. -/
theorem center_old_weight_cocycle (j : Fin C.atlas.count) (p : OrbitSurface C.lift.group) (z : ℂ)
    (hz : z ∈ ((centerFilledChart C.lift.group (sourceCuspEquiv C j)).symm.trans
      (oldFilledChart C.lift.group p)).source) :
    centerWeight z = oldWeight C ((oldFilledChart C.lift.group p)
      ((centerFilledChart C.lift.group (sourceCuspEquiv C j)).symm z))*
      ‖deriv ((centerFilledChart C.lift.group (sourceCuspEquiv C j)).symm.trans
        (oldFilledChart C.lift.group p)) z‖^2 := by
  let f := oldFilledChart C.lift.group p
  let g := centerFilledChart C.lift.group (sourceCuspEquiv C j)
  change z ∈ g.target ∧ g.symm z ∈ f.source at hz
  let x := f (g.symm z)
  have hx : x ∈ (f.symm.trans g).source := by
    change f (g.symm z) ∈ f.target ∧ f.symm (f (g.symm z)) ∈ g.source
    exact ⟨f.map_source hz.2,by rw [f.left_inv hz.2];exact g.map_target hz.1⟩
  have hvalue : g (f.symm x) = z := by
    change g (f.symm (f (g.symm z))) = z
    rw [f.left_inv hz.2,g.right_inv hz.1]
  have hforward := old_center_weight_cocycle C p j x hx
  change oldWeight C x = centerWeight (g (f.symm x))*‖deriv (f.symm.trans g) x‖^2 at hforward
  rw [hvalue] at hforward
  have hn := reverse_transition_norm_product C.lift.group f g
    (Or.inl ⟨p,rfl⟩) (Or.inr ⟨sourceCuspEquiv C j,rfl⟩) z hz
  change ‖deriv (f.symm.trans g) x‖^2 * ‖deriv (g.symm.trans f) z‖^2 = 1 at hn
  change centerWeight z = oldWeight C x*‖deriv (g.symm.trans f) z‖^2
  rw [hforward,mul_assoc,hn,mul_one]

section

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Original distinct cusp charts have disjoint sources; a repeated
original chart has the identity derivative, including the filled zero. -/
theorem group_center_center_weight_cocycle (c d : ParabolicCuspClass Γ) (z : ℂ)
    (hz : z ∈ ((centerFilledChart Γ c).symm.trans
      (centerFilledChart Γ d)).source) :
    centerWeight z = centerWeight ((centerFilledChart Γ d)
      ((centerFilledChart Γ c).symm z))*
      ‖deriv ((centerFilledChart Γ c).symm.trans
        (centerFilledChart Γ d)) z‖^2 := by
  classical
  change z ∈ (centerFilledChart Γ c).target ∧
    (centerFilledChart Γ c).symm z ∈ (centerFilledChart Γ d).source at hz
  by_cases hcd : c = d
  · subst d
    let f := centerFilledChart Γ c
    change z ∈ f.target ∧ f.symm z ∈ f.source at hz
    have heq : ((f.symm.trans f : OpenPartialHomeomorph ℂ ℂ) : ℂ → ℂ) =ᶠ[𝓝 z]
        (fun t => t) := by
      filter_upwards [f.open_target.mem_nhds hz.1] with t ht
      exact f.right_inv ht
    have hd : deriv (f.symm.trans f) z = 1 :=
      (heq.deriv_eq).trans (deriv_id z)
    change centerWeight z = centerWeight (f (f.symm z))*‖deriv (f.symm.trans f) z‖^2
    rw [f.right_inv hz.1,hd]
    norm_num
  · have hc : (centerFilledChart Γ c).symm z ∈ (centerFilledChart Γ c).source :=
      (centerFilledChart Γ c).map_target hz.1
    have hd := hz.2
    rw [centerFilledChart_source] at hc hd
    exact False.elim (Set.disjoint_left.mp (centerChart_ranges_disjoint Γ c d hcd) hc hd)

end

/-- Original distinct cusp charts have disjoint sources; a repeated
original chart has the identity derivative, including the filled zero. -/
theorem center_center_weight_cocycle (c d : ParabolicCuspClass C.lift.group) (z : ℂ)
    (hz : z ∈ ((centerFilledChart C.lift.group c).symm.trans
      (centerFilledChart C.lift.group d)).source) :
    centerWeight z = centerWeight ((centerFilledChart C.lift.group d)
      ((centerFilledChart C.lift.group c).symm z))*
      ‖deriv ((centerFilledChart C.lift.group c).symm.trans
        (centerFilledChart C.lift.group d)) z‖^2 :=
  group_center_center_weight_cocycle C.lift.group c d z hz
end WP.V5.Spectral.FilledWeightCocycle
