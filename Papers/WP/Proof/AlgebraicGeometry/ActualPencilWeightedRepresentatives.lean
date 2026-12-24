import Papers.WP.Proof.AlgebraicGeometry.ActualPencilWeightedCocycle

/-! Bounded representatives of actual multiplication table deformations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {K ι : Type} [Field K]

variable [Fintype ι] {B : Type} [CommRing B] [Algebra K[X] B]
    {w : ι → ℕ} {b : Basis ι K[X] B}

local notation "τ" => Algebra.traceForm K[X] B

namespace Weighted

variable {o : ι} {d : K[X]} (hd : d.Monic) (D : Denominator K[X] B d) (h : Weighted w b)
    (ho : b o = 1) (hw : ∀ i, i ≠ o → 1 ≤ w i) (hb : ∀ i, w i ≤ 2)

omit [Fintype ι] in
/-- Modulo a multiple of the denominator, every operator fixing the unit
has a representative of shifted degree bounded by the denominator degree. -/
theorem change_representative [Finite ι] (hd : d.Monic) (ho : b o = 1)
    (hw : ∀ i, i ≠ o → 1 ≤ w i) (hb : ∀ i, w i ≤ 2)
    (f : changes K[X] B) :
    ∃ g : changes K[X] B, ChangeFits w b d.natDegree (f - d • g).val := by
  let q (i j : ι) := b.equivFun (f.val (b i)) j /ₘ d
  let g := b.constr K[X] fun i => b.equivFun.symm (q i)
  have hg (i j : ι) : b.repr (g (b i)) j = q i j := by
    rw [show g (b i) = _ from b.constr_basis _ _ i]
    exact congrFun (b.equivFun.apply_symm_apply _) _
  have h₁ : g 1 = 0 := by
    apply b.repr.injective
    ext j
    rw [← ho, hg, map_zero]
    simp [q, ho, show f.val 1 = 0 from f.property]
  let G : changes K[X] B := ⟨g, h₁⟩
  refine ⟨G, ?_⟩
  intro i j
  by_cases hi : i = o
  · rw [hi, ho, show (f - d • G).val 1 = 0 from (f - d • G).property, map_zero]
    exact Bound.zero _ _
  change Bound _ _ (b.repr (f.val (b i) - d • g (b i)) j)
  rw [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply, hg, smul_eq_mul]
  let p := b.repr (f.val (b i)) j
  change Bound _ _ (p - d * (p /ₘ d))
  rw [← eq_sub_iff_add_eq.mpr (modByMonic_add_div _ _)]
  intro hp
  have he := degree_modByMonic_lt p hd
  rw [degree_eq_natDegree hp, degree_eq_natDegree hd.ne_zero, Nat.cast_lt] at he
  have := hw i hi
  have := hb j
  omega

include hd D h ho hw hb in
/-- Every affine infinitesimal deformation is equivalent to one that respects
the two weights of the pencil. This is where the upper bound two is used. -/
theorem cycle_representative (c : cycles K[X] B) :
    ∃ g : changes K[X] B, TableFits w b 0 (c - delta K[X] B g).val := by
  obtain ⟨g, hg⟩ := change_representative hd ho hw hb (D.numerator c)
  let z := c - delta K[X] B g
  have he : D.numerator z = D.numerator c - d • g := by
    unfold z
    rw [map_sub, D.numerator_delta]
  rw [← he] at hg
  refine ⟨g, ?_⟩
  intro i j
  have hh := h.preserve hg i j
  rw [D.numerator_apply] at hh
  exact Fits.divide hd.ne_zero (hh.shift (by omega))

end Weighted

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
