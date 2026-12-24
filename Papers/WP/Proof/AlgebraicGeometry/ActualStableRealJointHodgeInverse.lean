import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeBranches

/-! Reverse the actual geometric isomorphism and its holomorphic frame change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

open StableReal ComplexEtale

local notation "st" => Newton.stable

namespace Chart

variable {i j : Charts st} (x : (families st i).base) (y : (families st j).base)

local notation "D" => original i j x y
local notation "E" => original j i y x

def reverse : scheme x y ⟶ scheme y x :=
  ((E).universal (D).span.flip).choose

theorem reverse_factors : (D).span.flip.Factors (E).span (reverse x y) :=
  ((E).universal (D).span.flip).choose_spec.1

theorem reverse_source : reverse x y ≫ source y x = target x y :=
  (reverse_factors x y).1

theorem reverse_target : reverse x y ≫ target y x = source x y :=
  (reverse_factors x y).2.1

theorem reverse_etale : Etale (reverse x y) := by
  let _ : Etale (source y x) := (E).left
  have h : Etale (reverse x y ≫ source y x) := by
    rw [reverse_source]
    exact (D).right
  exact Etale.of_comp _ (source y x)

theorem reverse_matrix :
    (matrix j i y x).map (reverse x y).appTop.hom = (right x y).matrix (left x y) := by
  let _ := (D).isAffine st
  exact compare_along (E) (D).span.flip (D).right (D).left _ (reverse_etale x y)
    (reverse_factors x y) (patch j y).frame (patch i x).frame

theorem gl_reverse (v : Point (scheme x y)) :
    gl y x (v ≫ reverse x y) = (gl x y v)⁻¹ := by
  apply Units.ext
  change (matrix j i y x).map (complexPointEval (v ≫ reverse x y)) =
    ((right x y).matrix (left x y)).map (complexPointEval v)
  rw [← reverse_matrix]
  ext a b
  exact (DFunLike.congr_fun (eval_comp (reverse x y) v) (matrix j i y x a b)).symm

end Chart

namespace Character.Arrow

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {u : V} {a b : Patch u} (f : Arrow a b)

private theorem exists_inv :
    ∃ h : Arrow b a, ∀ᶠ t in 𝓝 u, h.branch t = f.branch t ≫ Chart.reverse a.x b.x := by
  have h : ∀ᶠ t in 𝓝 u, (f.branch t ≫ Chart.reverse a.x b.x) ≫ Chart.source b.x a.x =
      b.param t := by
    filter_upwards [f.target] with t ht
    rw [Category.assoc,Chart.reverse_source,ht]
  obtain ⟨d,hd,_⟩ := Chart.lift b.x a.x b.regular h.self_of_nhds
  have he : ∀ᶠ t in 𝓝 u, f.branch t ≫ Chart.reverse a.x b.x = d t := by
    refine hd.unique (p := id) (c := fun t => f.branch t ≫ Chart.reverse a.x b.x) tendsto_id ?_ h
    intro r
    exact ((show RegularNear _ u from
      f.lift.analytic.comp (Chart.reverse a.x b.x)).self_of_nhds r).continuousAt
  refine ⟨⟨d,?_,?_⟩,he.mono fun _ hr => hr.symm⟩
  · rw [hd.at_center]
    exact hd
  filter_upwards [he,f.lift.projects] with t ht ht'
  rw [← ht,Category.assoc,Chart.reverse_target,ht']

def inv : Arrow b a := f.exists_inv.choose

theorem inv_branch :
    ∀ᶠ t in 𝓝 u, f.inv.branch t = f.branch t ≫ Chart.reverse a.x b.x :=
  f.exists_inv.choose_spec

theorem inv_frame :
    ∀ᶠ t in 𝓝 u, f.inv.gauge.frame t = (f.gauge.frame t)⁻¹ := by
  filter_upwards [f.inv_branch] with t ht
  change Chart.gl b.x a.x (f.inv.branch t) = _
  rw [ht,Chart.gl_reverse]
  rfl

end Character.Arrow

end WP.AlgebraicGeometry.MarkedCurves.Hodge
