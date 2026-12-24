import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeComposition

/-! Regular and holomorphic cocycle identities on the genus-four chart isomorphism schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Chart

open StableReal ComplexEtale

local notation "st" => Newton.stable

variable {i j k : Charts st} (x : (families st i).base) (y : (families st j).base)
    (z : (families st k).base)

abbrev original (i j : Charts st) (x : (families st i).base) (y : (families st j).base) :=
  overlap st i j (patch i x).inc (patch j y).inc

local notation "D" => original i j x y
local notation "E" => original j k y z
local notation "J" => original i k x z

abbrev tripleScheme := pullback (target x y) (source y z)
abbrev first := pullback.fst (target x y) (source y z)
abbrev second := pullback.snd (target x y) (source y z)

def composition : tripleScheme x y z ⟶ scheme x z := Composable.compose (D) (E) (J)

theorem composition_source : composition x y z ≫ source x z = first x y z ≫ source x y :=
  Composable.compose_left (D) (E) (J)

theorem composition_target : composition x y z ≫ target x z = second x y z ≫ target y z :=
  Composable.compose_right (D) (E) (J)

theorem matrix_comp :
    (matrix i j x y).map (first x y z).appTop.hom *
      (matrix j k y z).map (second x y z).appTop.hom =
        (matrix i k x z).map (composition x y z).appTop.hom :=
  Composable.compare_comp (D) (E) (J) (patch i x).frame (patch j y).frame (patch k z).frame

private theorem read {S T : Scheme.{0}} (f : T ⟶ S) (v : Point T)
    (m : Matrix (Fin 4) (Fin 4) Γ(S, ⊤)) :
    (complexPointEval v).mapMatrix (m.map f.appTop.hom) = m.map (complexPointEval (v ≫ f)) := by
  ext a b
  exact DFunLike.congr_fun (eval_comp f v) (m a b)

theorem value_comp (v : Point (tripleScheme x y z)) :
    value x y (v ≫ first x y z) * value y z (v ≫ second x y z) =
      value x z (v ≫ composition x y z) := by
  have h := congrArg (complexPointEval v).mapMatrix (matrix_comp x y z)
  rw [map_mul, read, read, read] at h
  exact h

theorem gl_comp (v : Point (tripleScheme x y z)) :
    gl x y (v ≫ first x y z) * gl y z (v ≫ second x y z) = gl x z (v ≫ composition x y z) :=
  Units.ext (value_comp x y z v)

theorem gl_pair (v : Point (scheme x y)) (w : Point (scheme y z))
    (h : v ≫ target x y = w ≫ source y z) :
    gl x y v * gl y z w = gl x z (pullback.lift v w h ≫ composition x y z) := by
  have e := gl_comp x y z (pullback.lift v w h)
  rw [first,second,pullback.lift_fst,pullback.lift_snd] at e
  exact e

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : V}

private theorem unique_lift {S T : Scheme.{0}} {q : T ⟶ S} {a : V → Point S}
    {b d : V → Point T} {v : Point T}
    (h : PointLift q a u v b) (hd : AnalyticPoints d u)
    (hv : d u = v) (he : ∀ᶠ t in 𝓝 u, d t ≫ q = a t) :
    ∀ᶠ t in 𝓝 u, d t = b t := by
  refine h.unique (p := id) (c := d) tendsto_id ?_ he
  intro s
  have hr : AnalyticAt ℂ (fun y => complexPointEval (d y) s) u :=
    (show RegularNear _ u from hd).self_of_nhds s
  rw [← hv]
  exact hr.continuousAt.tendsto

/-- Independently lifted analytic branches agree with composition as germs. -/
theorem gl_lift [CompleteSpace V] {a : V → Point (Spec (patch i x).ring)}
    {v : Point (scheme x y)} {w : Point (scheme y z)}
    (h : v ≫ target x y = w ≫ source y z)
    {b : V → Point (scheme x y)} {c : V → Point (scheme y z)}
    {d : V → Point (scheme x z)}
    (hb : PointLift (source x y) a u v b)
    (hc : PointLift (source y z) (fun t => b t ≫ target x y) u w c)
    (hd : PointLift (source x z) a u (pullback.lift v w h ≫ composition x y z) d) :
    ∀ᶠ t in 𝓝 u, gl x y (b t) * gl y z (c t) = gl x z (d t) := by
  let _ : IsAffine (tripleScheme x y z) := Composable.affine (D) (E)
  let _ : IsAffine (scheme x y) := (D).isAffine st
  let _ : Etale (first x y z) := Composable.first_etale (D) (E)
  have he : pullback.lift v w h ≫ first x y z = b u :=
    (pullback.lift_fst _ _ _).trans hb.at_center.symm
  obtain ⟨e,hl⟩ := affine_lift (first x y z) hb.analytic he
  have h₂ : ∀ᶠ t in 𝓝 u, e t ≫ second x y z = c t := by
    refine unique_lift hc (hl.analytic.comp (second x y z)) ?_ ?_
    · rw [hl.at_center,second,pullback.lift_snd]
    filter_upwards [hl.projects] with t ht
    rw [← ht,Category.assoc,Category.assoc]
    exact congrArg (e t ≫ ·) pullback.condition.symm
  have h₃ : ∀ᶠ t in 𝓝 u, e t ≫ composition x y z = d t := by
    refine unique_lift hd (hl.analytic.comp (composition x y z)) ?_ ?_
    · rw [hl.at_center]
    filter_upwards [hl.projects,hb.projects] with t ht ht'
    rw [Category.assoc,composition_source,← Category.assoc,ht,ht']
  filter_upwards [hl.projects,h₂,h₃] with t h₁ h₂' h₃'
  rw [← h₁,← h₂',← h₃']
  exact gl_comp x y z (e t)

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Chart
