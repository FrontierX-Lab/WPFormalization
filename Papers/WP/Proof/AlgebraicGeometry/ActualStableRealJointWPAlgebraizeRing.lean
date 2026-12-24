import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeDenominator
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeOpens

/-! The pullback of regular functions on a matched pair is a ring map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {Y Z : Physical.Object g n} [Smooth Y.prestable.projection] [Smooth Z.prestable.projection]
    {f : Surface hr Y → Surface hr Z}
local notation "X" => Y.prestable.curve
local notation "T" => Z.prestable.curve
local notation "p" => Y.prestable.projection
local notation "q" => Z.prestable.projection
local notation "M" => Surface hr Y
local notation "N" => Surface hr Z

variable {U : Y.prestable.curve.Opens} {V : Z.prestable.curve.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen V)
local notation "ev" => actualMarkedOpenEvaluation

include hU in
theorem eval_ext (hr : 2 < 2 * g + n) {a b : Γ(X,U)}
    (h : ∀ x : Surface hr Y, ∀ hx : site x ∈ U,
      ev x.point U (in_open.mp hx) a = ev x.point U (in_open.mp hx) b) : a = b := by
  let _ := Surface.connected hr Y
  obtain ⟨x⟩ := (inferInstance : Nonempty (Surface hr Y))
  obtain ⟨y,_,hy⟩ := component_nonsingleton x
  let _ : Nontrivial (Surface hr Y) := ⟨y,x,hy⟩
  by_contra hn
  have he := exceptional hr (denominator_open (a - b) (sub_ne_zero.mpr hn))
  apply infinite_of_mem_nhds x _ he
  filter_upwards with w hw
  obtain ⟨hu,hv⟩ := read_ne_zero hU (a - b) hw
  rw [readSection,dite_eq_left (in_open.mp hu),map_sub,h w hu,sub_self] at hv
  exact hv rfl

include hU in
omit [Smooth Z.prestable.projection] in
theorem pull_ring (hf : ∀ x, site x ∈ U → site (f x) ∈ V)
    (hl : ∀ t : Γ(T,V), ∃ s : Γ(X,U), ∀ x, site x ∈ U → readSection s x = readSection t (f x)) :
    ∃ r : Γ(T,V) ⟶ Γ(X,U), ∀ x : M, ∀ hx : site x ∈ U, ∀ t : Γ(T,V),
      ev x.point U (in_open.mp hx) (r t) = ev (f x).point V (in_open.mp (hf x hx)) t := by
  choose s hs using hl
  have he (x : M) (hx : site x ∈ U) (t : Γ(T,V)) :
      ev x.point U (in_open.mp hx) (s t) = ev (f x).point V (in_open.mp (hf x hx)) t := by
    have h := hs t x hx
    rwa [readSection,readSection,dite_eq_left (in_open.mp hx),
      dite_eq_left (in_open.mp (hf x hx))] at h
  let r : Γ(T,V) →+* Γ(X,U) :=
    { toFun := s
      map_zero' := eval_ext hU hr (fun x hx => by simp only [he x hx,map_zero])
      map_one' := eval_ext hU hr (fun x hx => by simp only [he x hx,map_one])
      map_add' := fun a b => eval_ext hU hr (fun x hx => by simp only [he x hx,map_add])
      map_mul' := fun a b => eval_ext hU hr (fun x hx => by simp only [he x hx,map_mul]) }
  exact ⟨CommRingCat.ofHom r, he⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
