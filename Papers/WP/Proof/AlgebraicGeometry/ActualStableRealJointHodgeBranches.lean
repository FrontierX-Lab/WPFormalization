import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCup

/-! Complex parameters in the actual affine frames and composable branches of isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open StableReal ComplexEtale

local notation "st" => Newton.stable

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : V}

/-- An analytic parametrization into a framed patch of the genus-four atlas. -/
structure Patch (u : V) where
  i : Charts st
  x : (families st i).base
  param : V → Point (Spec (Chart.patch i x).ring)
  regular : AnalyticPoints param u

/-- An analytic branch through the isomorphism scheme, with its source and target. -/
structure Arrow (a b : Patch u) where
  branch : V → Point (Chart.scheme a.x b.x)
  lift : PointLift (Chart.source a.x b.x) a.param u (branch u) branch
  target : ∀ᶠ v in 𝓝 u, branch v ≫ Chart.target a.x b.x = b.param v

namespace Arrow

variable {a b c : Patch u} (f : Arrow a b) (g : Arrow b c)

def gauge : Gauge u where
  frame v := Chart.gl a.x b.x (f.branch v)
  regular i j :=
    ((Chart.holomorphic a.x b.x f.lift.analytic).self_of_nhds i j).1

theorem compatible :
    f.branch u ≫ Chart.target a.x b.x = g.branch u ≫ Chart.source b.x c.x :=
  f.target.self_of_nhds.trans g.lift.projects.self_of_nhds.symm

def center : Point (Chart.scheme a.x c.x) :=
  pullback.lift (f.branch u) (g.branch u) (f.compatible g) ≫ Chart.composition a.x b.x c.x

theorem center_source : f.center g ≫ Chart.source a.x c.x = a.param u := by
  rw [center,Category.assoc,Chart.composition_source,Chart.first,pullback.lift_fst_assoc]
  exact f.lift.projects.self_of_nhds

private theorem agrees {S T : Scheme.{0}} {q : T ⟶ S} {k : V → Point S}
    {d e : V → Point T} {v : Point T}
    (h : PointLift q k u v d) (he : AnalyticPoints e u)
    (hv : e u = v) (hp : ∀ᶠ t in 𝓝 u, e t ≫ q = k t) :
    ∀ᶠ t in 𝓝 u, e t = d t := by
  refine h.unique (p := id) (c := e) tendsto_id ?_ hp
  intro s
  have hr : AnalyticAt ℂ (fun y => complexPointEval (e y) s) u :=
    (show RegularNear _ u from he).self_of_nhds s
  rw [← hv]
  exact hr.continuousAt.tendsto

variable [CompleteSpace V]

private theorem projects {d : V → Point (Chart.scheme a.x c.x)}
    (hd : PointLift (Chart.source a.x c.x) a.param u (f.center g) d) :
    ∀ᶠ t in 𝓝 u, d t ≫ Chart.target a.x c.x = c.param t := by
  let D := Chart.original a.i b.i a.x b.x
  let E := Chart.original b.i c.i b.x c.x
  let _ : IsAffine (Chart.tripleScheme a.x b.x c.x) := Composable.affine D E
  let _ : IsAffine (Chart.scheme a.x b.x) := D.isAffine st
  let _ : Etale (Chart.first a.x b.x c.x) := Composable.first_etale D E
  have h : pullback.lift _ _ (f.compatible g) ≫ Chart.first a.x b.x c.x = f.branch u :=
    pullback.lift_fst _ _ _
  obtain ⟨e,hl⟩ := affine_lift _ f.lift.analytic h
  have h₂ : ∀ᶠ t in 𝓝 u, e t ≫ Chart.second a.x b.x c.x = g.branch t := by
    refine agrees g.lift (hl.analytic.comp (Chart.second a.x b.x c.x)) ?_ ?_
    · rw [hl.at_center,Chart.second,pullback.lift_snd]
    filter_upwards [hl.projects,f.target] with t ht ht'
    rw [← ht',← ht,Category.assoc,Category.assoc]
    exact congrArg (e t ≫ ·) pullback.condition.symm
  have h₃ : ∀ᶠ t in 𝓝 u, e t ≫ Chart.composition a.x b.x c.x = d t := by
    refine agrees hd (hl.analytic.comp (Chart.composition a.x b.x c.x)) ?_ ?_
    · rw [hl.at_center]; rfl
    filter_upwards [hl.projects,f.lift.projects] with t ht ht'
    rw [Category.assoc,Chart.composition_source,← Category.assoc,ht,ht']
  filter_upwards [h₂,h₃,g.target] with t he hf ht
  rw [← hf,Category.assoc,Chart.composition_target,← Category.assoc,he,ht]

private theorem exists_comp :
    ∃ h : Arrow a c, h.branch u = f.center g := by
  obtain ⟨d,hd,_⟩ := Chart.lift a.x c.x a.regular (f.center_source g)
  refine ⟨⟨d,?_,f.projects g hd⟩,hd.at_center⟩
  rw [hd.at_center]
  exact hd

/-- Composition is the branch through the point representing the composed isomorphism. -/
def comp : Arrow a c := (f.exists_comp g).choose

theorem comp_center : (f.comp g).branch u = f.center g := (f.exists_comp g).choose_spec

theorem comp_frame :
    ∀ᶠ t in 𝓝 u, (f.comp g).gauge.frame t = f.gauge.frame t * g.gauge.frame t := by
  have hg : PointLift (Chart.source b.x c.x)
      (fun t => f.branch t ≫ Chart.target a.x b.x) u (g.branch u) g.branch := by
    refine ⟨rfl,?_,g.lift.analytic,?_⟩
    · filter_upwards [g.lift.projects,f.target] with t h₁ h₂
      exact h₁.trans h₂.symm
    intro Y l p e hp he hj
    refine g.lift.unique hp he ?_
    filter_upwards [hj,hp.eventually f.target] with t h₁ h₂
    exact h₁.trans h₂
  have hd := (f.comp g).lift
  rw [f.comp_center g] at hd
  filter_upwards [Chart.gl_lift a.x b.x c.x (f.compatible g) f.lift hg hd] with t ht
  exact ht.symm

theorem comp_coeff : (f.comp g).gauge.coeff = f.gauge.coeff * g.gauge.coeff := by
  rw [← Gauge.coeff_mul]
  have h : (f.comp g).gauge.frame u = (f.gauge * g.gauge).frame u :=
    (f.comp_frame g).self_of_nhds
  rw [Gauge.coeff,Gauge.coeff,h]

theorem comp_back : (f.comp g).gauge.back = g.gauge.back * f.gauge.back := by
  rw [← Gauge.back_mul]
  have h : (f.comp g).gauge.frame u = (f.gauge * g.gauge).frame u :=
    (f.comp_frame g).self_of_nhds
  rw [Gauge.back,Gauge.back,h]

theorem comp_diff_eq : (f.comp g).gauge.diff = (f.gauge * g.gauge).diff := by
  ext i j
  have h : (fun t => ((f.comp g).gauge.frame t).val i j) =ᶠ[𝓝 u]
      (fun t => ((f.gauge * g.gauge).frame t).val i j) := by
    filter_upwards [f.comp_frame g] with t ht
    rw [ht]
    rfl
  simp only [Gauge.diff,Matrix.of_apply,h.fderiv_eq]

theorem comp_diff :
    (f.comp g).gauge.diff = f.gauge.diff * g.gauge.coeff + f.gauge.coeff * g.gauge.diff :=
  (f.comp_diff_eq g).trans (f.gauge.diff_mul g.gauge)

end Arrow

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
