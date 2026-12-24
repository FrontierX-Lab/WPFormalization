import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedStabilizerWeight

/-! Comparison sheets over a product of two genuine atlas cutoffs. -/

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

def glued (P : Pieces Y d) (Q : Pieces Z e)
    (i : Index Y) (j : Index Z) (x : Model d) (y : Model e) :
    Join (P.curve i x) (Q.curve j y) := join _ _

abbrev Sheets (i : Index Y) (j : Index Z) (x : Model d) (y : Model e) :=
  Σ z : u.support × v.support,
    let L := glued P Q u.target v.target z.1.val z.2.val
    {w : (glued P Q i j x y).family ⟶ L.family // Preserves (glued P Q i j x y) L w}

def sheets (i : Index Y) (j : Index Z) (x : Model d) (y : Model e) :
    (P.Sheets i u.target x u.support × Q.Sheets j v.target y v.support) ≃ Sheets u v i j x y where
  toFun p := ⟨(p.1.1,p.2.1),branchEquiv _ _ (p.1.2,p.2.2)⟩
  invFun z :=
    let p := (branchEquiv (glued P Q i j x y)
      (glued P Q u.target v.target z.1.1.val z.1.2.val)).symm z.2
    (⟨z.1.1,p.1⟩,⟨z.1.2,p.2⟩)
  left_inv p := by
    dsimp only
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    dsimp only
    simp only [Prod.mk.eta,Equiv.apply_symm_apply]

variable (R : P.Pairs) (S : Q.Pairs)

def weight (i : Index Y) (j : Index Z) (x : Model d) (y : Model e) : ℝ :=
  ∑ᶠ z : Sheets u v i j x y, u.weight z.1.1.val * v.weight z.1.2.val

theorem product_weight (hx : x ∈ (P i).coordinates.domain)
    (hy : y ∈ (Q j).coordinates.domain) :
    weight u v i j x y = mass R u i x * mass S v j y := by
  classical
  let _ := finite_sheets u R hx
  let _ := finite_sheets v S hy
  let _ := Fintype.ofFinite (P.Sheets i u.target x u.support)
  let _ := Fintype.ofFinite (Q.Sheets j v.target y v.support)
  rw [weight,mass_sheets R u hx,mass_sheets S v hy]
  have ht := finsum_eq_of_bijective (sheets u v i j x y) (Equiv.bijective _)
    (f := fun p => u.weight p.1.1.val * v.weight p.2.1.val)
    (g := fun z => u.weight z.1.1.val * v.weight z.1.2.val) (fun _ => rfl)
  rw [← ht,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem partition {N M : ℕ} (U : FiniteCover P N) (V : FiniteCover Q M)
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (Q j).coordinates.domain) :
    (∑ r, ∑ s, weight (U.normalized R r) (V.normalized S s) i j x y) = 1 := by
  simp only [product_weight _ _ R S hx hy,← Finset.mul_sum,
    V.partition S hy,U.partition R hx,mul_one]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
