import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingScalar

/-! The Hermitian traces of the two sides over ordered clutching arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open ComplexEtale ComplexEtale.Pieces

local notation "pt" => Spec (CommRingCat.of ℂ)
variable {g h m n d e : ℕ} {ι κ : Type}
    {Y : ι → Family g (m + 1)} {Z : κ → Family h (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e}
    (u : Cutoff P) (v : Cutoff Q)
    {i : Index Y} {j : Index Z} {x : Model d} {y : Model e}

variable (R : P.Pairs) (S : Q.Pairs)

include R S in
theorem trace_product (hx : x ∈ (P i).coordinates.domain)
    (hy : y ∈ (Q j).coordinates.domain)
    (α : P.Sheets i u.target x u.support → ℝ)
    (β : Q.Sheets j v.target y v.support → ℝ)
    (γ : Sheets u v i j x y → ℝ)
    (hγ : ∀ a b, γ (sheets u v i j x y (a, b)) = α a * β b) :
    ∑ᶠ z, γ z = (∑ᶠ a, α a) * ∑ᶠ b, β b := by
  classical
  let _ := finite_sheets u R hx
  let _ := finite_sheets v S hy
  let _ := Fintype.ofFinite (P.Sheets i u.target x u.support)
  let _ := Fintype.ofFinite (Q.Sheets j v.target y v.support)
  have ht := finsum_eq_of_bijective (sheets u v i j x y) (Equiv.bijective _)
    (f := fun p => α p.1 * β p.2) (g := γ) (fun _ => (hγ _ _).symm)
  rw [← ht,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

def leftTrace (i : Index Y) (j : Index Z) (x : Model d) (y : Model e) (t : Fin m) : ℝ :=
  ∑ᶠ z : Sheets u v i j x y, (u.weight z.1.1.val * v.weight z.1.2.val) *
    Complex.normSq (scalar z.2.val (t.castAdd n) (leftFrame P Q i j x y t)
      (leftFrame P Q u.target v.target z.1.1.val z.1.2.val t))

theorem left_trace (hx : x ∈ (P i).coordinates.domain)
    (hy : y ∈ (Q j).coordinates.domain) (t : Fin m) :
    leftTrace u v i j x y t = metricTrace R u i t.castSucc x * mass S v j y := by
  rw [leftTrace,trace_sheets R u _ hx,mass_sheets S v hy]
  refine trace_product u v R S hx hy _ _ _ ?_
  intro a b
  dsimp only [sheets,Equiv.coe_fn_mk]
  rw [branchEquiv_apply,left_scalar]
  ring

def rightTrace (i : Index Y) (j : Index Z) (x : Model d) (y : Model e) (t : Fin n) : ℝ :=
  ∑ᶠ z : Sheets u v i j x y, (u.weight z.1.1.val * v.weight z.1.2.val) *
    Complex.normSq (scalar z.2.val (t.natAdd m) (rightFrame P Q i j x y t)
      (rightFrame P Q u.target v.target z.1.1.val z.1.2.val t))

theorem right_trace (hx : x ∈ (P i).coordinates.domain)
    (hy : y ∈ (Q j).coordinates.domain) (t : Fin n) :
    rightTrace u v i j x y t = mass R u i x * metricTrace S v j t.castSucc y := by
  rw [rightTrace,mass_sheets R u hx,trace_sheets S v _ hy]
  refine trace_product u v R S hx hy _ _ _ ?_
  intro a b
  dsimp only [sheets,Equiv.coe_fn_mk]
  rw [branchEquiv_apply,right_scalar]
  ring

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
