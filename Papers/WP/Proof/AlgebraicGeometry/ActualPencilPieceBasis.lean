import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMonomialCoordinates

/-! Each graded piece in the parameter family has a finite basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

local notation "P" => MvPolynomial Bool R

variable [Fintype ι] [DecidableEq ι] {o : ι} [Algebra ℂ R] (p : Coord d o →ₐ[ℂ] R)

local notation "π" => Carrier.coordinates (universal_good d o) (MvPolynomial.map p.toRingHom)

variable {n : ℕ}

theorem piece_expansion (x : Fibre p) (hx : x ∈ grade p n) :
    x = ∑ z : Monomial d n, homogeneousTerm p z ((π x z.val.1).coeff (exponent z)) := by
  apply (π).injective
  funext i
  apply MvPolynomial.ext
  intro e
  rw [sum_coeff]
  by_cases hi : d i + e false + e true = n
  · let z : Monomial d n := Monomial.mk (i, e false) (by dsimp; omega)
    have he : exponent z = e := by
      apply Finsupp.ext
      intro b
      cases b
      · rfl
      · change n - (d i + e false) = e true
        omega
    have hz : z.val.1 = i := rfl
    rw [Finset.sum_eq_single z]
    · simp [hz, he]
    · exact fun w _ hw => ite_eq_right fun h => hw
        (exponent_injective (h.1.trans hz.symm) (h.2.trans he.symm))
    · simp
  · rw [Finset.sum_eq_zero]
    · apply notMem_support_iff.mp
      intro h
      have a := (grade_iff p).mp hx i
      have hd := a.1.degree_eq_sum_deg_support h
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum, Fintype.sum_bool] at hd
      have hl : d i ≤ n := le_of_not_gt fun hh =>
        mem_support_iff.mp h (by rw [a.2 hh]; rfl)
      omega
    · intro z _
      exact ite_eq_right fun h => hi (by rw [← h.1, ← h.2, exponent_total])

theorem piece_iff_mem {x : Fibre p} : Piece p n x ↔ x ∈ grade p n := by
  constructor
  · rintro ⟨r,rfl⟩
    exact Submodule.sum_mem _ fun z _ => term_mem _ _ _
  · exact fun hx => ⟨_, piece_expansion p x hx⟩

def readPiece (n : ℕ) : grade p n ≃ₗ[R] (Monomial d n → R) where
  toFun x z := (π x.val z.val.1).coeff (exponent z)
  invFun r := ⟨∑ z, homogeneousTerm p z (r z),
    Submodule.sum_mem _ fun z _ => term_mem _ _ _⟩
  left_inv x := Subtype.ext (piece_expansion p x.val x.property).symm
  right_inv r := funext (extract p r)
  map_add' x y := by
    funext z
    simp
  map_smul' r x := by
    funext z
    change (π (r • x.val) z.val.1).coeff (exponent z) = r * (π x.val z.val.1).coeff (exponent z)
    rw [coord_smul p]
    simp

def pieceBasis (n : ℕ) : Module.Basis (Monomial d n) R (grade p n) :=
  (Pi.basisFun R _).map (readPiece p n).symm

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
