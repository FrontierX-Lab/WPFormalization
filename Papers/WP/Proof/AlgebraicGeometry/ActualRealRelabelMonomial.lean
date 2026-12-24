import Papers.WP.Proof.AlgebraicGeometry.ActualRealRelabelAtlas

/-! Pure cotangent products on any finite cover and their reindexing formula. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}



open Pieces
open scoped DirectSum

variable {P : Pieces Y d} (R : P.Pairs) {N : ℕ} (U : P.FiniteCover N)

def product {A : Type} [CommRing A] (p : Fin n → A) (e : Fin n → ℕ) : A :=
  ∏ i, p i ^ e i

def ofOne {I E : Type} (C : OpenSmoothChartArrows I E (RealModel d))
    (p : Fin n → C.evenClass 1) (i : Fin n) : C.evenCohomologyRing :=
  DirectSum.of C.evenClass 1 (p i)

theorem product_reindex {A : Type} [CommRing A] (p : Fin n → A) (e : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) : product (p ∘ σ) (e ∘ σ) = product p e :=
  Equiv.prod_comp σ fun i => p i ^ e i

theorem product_zero {A : Type} [CommRing A] (k : A) (p : Fin n → A) (e : Fin n → ℕ) :
    k ^ 0 * (∏ i, p i ^ e i) = product p e := by rw [pow_zero, one_mul]; rfl

def degree (p : Fin n → (realDiagram R).evenClass 1) (e : Fin n → ℕ) : ℝ :=
  (realDiagram R).integrateEven d (U.pair R)
    (@product n _ (realDiagram R).evenCohomologyCommRing (ofOne (realDiagram R) p) e)

theorem reindex (p : Fin n → (realDiagram R).evenClass 1) (e : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    degree R U (p ∘ σ) (e ∘ σ) = degree R U p e := by
  unfold degree
  refine congrArg ((realDiagram R).integrateEven d (U.pair R)) ?_
  exact @product_reindex n _ (realDiagram R).evenCohomologyCommRing (ofOne (realDiagram R) p) e σ

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

theorem compactMixed_zero (h : CompactSpace (domains hr).Orbits)
    {N : ℕ} (U : (domains hr).FiniteCover N) (e : Fin n → ℕ) :
    compactMixed hr h 0 e = Relabel.degree (comparisons hr) U (psi hr) e := by
  refine (congrArg (integrateOfCompact hr h)
    (@Relabel.product_zero n _ (ring hr) (kappa₁ hr) (marked hr) e)).trans ?_
  unfold integrateOfCompact
  rw [topPair_eq hr h U]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
