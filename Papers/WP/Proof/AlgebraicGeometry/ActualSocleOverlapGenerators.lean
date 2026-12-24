import Papers.WP.Proof.AlgebraicGeometry.ActualSocleGeneratorPairs

/-! Generation on a fibre product over any separated scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover

variable {X X₀ T S Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable [Algebra A B]

local notation "ι" => algebraMap A B
variable {e : A} {x y : B}
local notation "δ" => ι e
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)

variable {H D : Type} [CommRing H] [CommRing D] [Algebra A H] [Algebra A D]
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

private theorem other_mem {u v p : B} {t : A} (G : Subalgebra A B) (hp : p ∈ G)
    (hu : u * v = ι t) (hr : u * p = 1) : v ∈ G := by
  have hv : v = ι t * p := by rw [← hu, mul_comm u, mul_assoc, hr, mul_one]
  rw [hv]
  exact G.mul_mem (G.algebraMap_mem _) hp

theorem overlap_generates [X.IsSeparated] (i : B →ₐ[A] H) (j : D →ₐ[A] H)
    {a : SB ⟶ X} {d : Spec (CommRingCat.of D) ⟶ X}
    (h : IsPullback (test i) (test j) a d)
    {p : D} {t : A} (b : Bool)
    (hg : Generates A δ x y) (hg' : Generates A (κ e) (κ t) p)
    (hxy : δ ∣ x * y - ι t) (hp : η e ∣ (if b then i y else i x) * j p - 1) :
    Generates A (η e) (if b then i y else i x) (j p) := by
  let r := reduce (η e)
  let u := if b then i y else i x
  let G := Algebra.adjoin A ({r u, r (j p)} : Set (closed (η e)))
  have hu : r u ∈ G := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hn : r (j p) ∈ G := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hw : r u * r (j p) = 1 := by
    rw [← map_mul, ← map_one r]
    exact reduce_eq.mpr hp
  have ht : r (i x) * r (i y) = algebraMap A (closed (η e)) t := by
    change r (i x) * r (i y) = r (η t)
    rw [← map_mul, ← map_mul, ← i.commutes t]
    apply reduce_eq.mpr
    rw [← map_sub, ← i.commutes]
    exact map_dvd i hxy
  have hmem : r (i x) ∈ G ∧ r (i y) ∈ G := by
    cases b
    · exact ⟨hu, other_mem G hn ht hw⟩
    exact ⟨other_mem G hn ((mul_comm _ _).trans ht) hw, hu⟩
  have hk : r (j (κ t)) ∈ G := by
    rw [j.commutes]
    exact G.algebraMap_mem t
  let π := Ideal.Quotient.mkₐ A (Ideal.span {η e})
  have hgall : G.comap π = ⊤ :=
    generates_on_pullback h _ (hg.mem i G hmem.1 hmem.2) (hg'.mem j G hk hn)
  apply top_unique
  intro z _
  obtain ⟨u, rfl⟩ := reduce_surjective (η e) z
  exact (show u ∈ G.comap π from hgall.symm ▸ trivial)

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
