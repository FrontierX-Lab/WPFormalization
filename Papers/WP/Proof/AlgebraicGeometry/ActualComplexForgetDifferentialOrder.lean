import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetUnitExtraction

/-! Signed order of a canonical differential in an actual fibre disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

namespace Disk

variable {X : Scheme.{0}} {p : X ⟶ k} (D : Disk p) {x : ℂ} {U V : X.Opens}


open WP.AlgebraicGeometry.CurveGenus SignedDegree

open WP.Geometry WP.Geometry.ModuleHomSheaf Moving.Radial
variable [X.IsSeparated] (A : ∀ y : X, ActualRelativeCanonicalModuleFrame p y)
    (i j : X)

def ratio := D.readOn (coefficient A (inf_le_left :
  (A i).originalOpen ⊓ (A j).originalOpen ≤ _) inf_le_right)

theorem read_ratio (a : U ≤ (A i).originalOpen) (b : U ≤ (A j).originalOpen)
    (h : ⊤ ≤ D.point x ⁻¹ᵁ U) :
    D.ratio A i j x = actualMarkedOpenEvaluation (D.point x) U h (coefficient A a b) := by
  unfold ratio
  rw [← D.read_restrict (le_inf a b) _ h,coefficient_restrict,D.readOn_eq _ h]

variable {A i j} (E : Expansion A j i)

theorem signed_value (h : D.point 0 = E.s) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
        (⊤ ≤ D.point z ⁻¹ᵁ (E.W ⊓ (A j).originalOpen)) ∧
        D.ratio A i j z = localSection u E.order z := by
  obtain ⟨v,hv,hv₀,he,hp⟩ := D.extract_unit E.toParameter h
  have ha : ⊤ ≤ D.point 0 ⁻¹ᵁ E.W := h.symm ▸ E.inside
  let f := D.readOn (E.u : Γ(X,E.W))
  have hf : AnalyticAt ℂ f 0 :=
    D.analytic_readOn _ (mem_closedBall_self D.pos.le) ha
  have hn : f 0 ≠ 0 := by
    unfold f
    rw [D.readOn_eq _ ha]
    exact (E.u.isUnit.map _).ne_zero
  let u : ℂ → ℂ := fun z => f z * v z ^ E.b / v z ^ E.a
  refine ⟨u,(hf.mul (hv.pow _)).div (hv.pow _) (pow_ne_zero _ hv₀),
    div_ne_zero (mul_ne_zero hn (pow_ne_zero _ hv₀)) (pow_ne_zero _ hv₀),?_⟩
  filter_upwards [hp,hv.continuousAt.eventually_ne hv₀] with z hz hv' hnz
  have hw := hz hnz
  refine ⟨hw,?_⟩
  let a := actualMarkedOpenEvaluation (D.point z) _ hw
  have eq := congrArg a E.formula
  rw [map_mul,map_pow,← D.read_ratio A i j _ _ hw] at eq
  have hm := hw.trans ((D.point z).preimage_mono inf_le_left)
  have H (s : Γ(X,E.W)) : a (SignedDegree.restrict inf_le_left s) = D.readOn s z := by
    rw [← D.read_restrict inf_le_left s hw,D.readOn_eq _ hw]
  rw [H,H,he] at eq
  have hs : D.readOn ((E.u : Γ(X,E.W)) * E.t ^ E.b) z = f z * (z * v z) ^ E.b := by
    unfold f
    rw [← he,D.readOn_eq _ hm,D.readOn_eq _ hm,D.readOn_eq _ hm,map_mul,map_pow]
  rw [hs] at eq
  rw [localSection,Expansion.order,zpow_sub₀ hnz,zpow_natCast,zpow_natCast]
  unfold u
  apply mul_right_cancel₀ (pow_ne_zero E.a (mul_ne_zero hnz hv'))
  rw [eq,mul_pow,mul_pow]
  field_simp

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
