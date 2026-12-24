import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapValue
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.CauchyEvaluation

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ActualBoundaryGraph
open Set WP.External WP.V5.Stage1.BoundaryGraph
open scoped BigOperators

/-- The actual coefficient numerator: unstable same-G cap product times the
same-G stable exterior genus sum. Every vertex coefficient is a WP volume. -/
def classifiedGraphSeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w N : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) : PowerSeries ℝ :=
  capProductSeries P G b q Lc * stableBoundarySeries P G w N p Ls

def classifiedGraphValue (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w N : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, PowerSeries.coeff j (classifiedGraphSeries P G b w N q p Lc Ls) * x^j

lemma cap_product_coefficient_nonnegative (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (q : Fin b → ℕ) (hq : ∀ i, 1 ≤ q i) (L : ∀ i, Fin (q i) → ℝ)
    (hL : ∀ i t, 0 ≤ L i t) : ∀ j, 0 ≤ PowerSeries.coeff j (capProductSeries P G b q L) := by
  apply coeff_prod_nonnegative
  intro i _ j
  simpa only [boundarySeries,PowerSeries.coeff_mk] using
    (boundary_coefficient_sandwich P G 0 (q i) (hq i) (L i) (hL i) j).1

lemma stable_boundary_coefficient_nonnegative (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (w N : ℕ) (p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, 0 ≤ L i t) (j : ℕ) : 0 ≤ PowerSeries.coeff j (stableBoundarySeries P G w N p L) :=
  (allocated_boundary_sandwich P G p L (stableNatAllocations w N p) hp hL j).1

lemma classified_graph_hasSum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w N : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2) (hp : ∀ i, 1 ≤ p i)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ)
    (hLc : ∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) (hLs : ∀ i t, 0 ≤ Ls i t)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    HasSum (fun j : ℕ => PowerSeries.coeff j (classifiedGraphSeries P G b w N q p Lc Ls) * x^j)
      (capProductValue P G b q Lc x * stableBoundaryValue P G w N p Ls x) := by
  exact formal_cauchy_hasSum (capProductSeries P G b q Lc) (stableBoundarySeries P G w N p Ls)
    x _ _ hx.1 (cap_product_coefficient_nonnegative P G b q hq Lc (fun i t => (hLc i t).1))
      (stable_boundary_coefficient_nonnegative P G w N p hp Ls hLs)
        (cap_product_hasSum P G b q hq hq2 L₀ hL₀ Lc hLc x ⟨hx.1,hx.2.le⟩)
          (allocated_boundary_hasSum P G p Ls (stableNatAllocations w N p) hp hLs x hx)

/-- Literal finite Cauchy-product evaluation on the same common realization. -/
theorem classified_graph_value_factorization (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w N : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ)
    (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2) (hp : ∀ i, 1 ≤ p i)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ)
    (hLc : ∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) (hLs : ∀ i t, 0 ≤ Ls i t)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    classifiedGraphValue P G b w N q p Lc Ls x =
      capProductValue P G b q Lc x * stableBoundaryValue P G w N p Ls x :=
  (classified_graph_hasSum P G b w N q p hq hq2 hp L₀ hL₀ Lc Ls hLc hLs x hx).tsum_eq

end WP.V5.Stage1.ActualBoundaryGraph
