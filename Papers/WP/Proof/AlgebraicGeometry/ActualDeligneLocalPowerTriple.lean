import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalProjectionBasis

/-! A single determinant open trivializes all three factors of the logarithmic self-pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}

variable {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
variable {s : R} {u : Fin r → ringOf F}

theorem LocalBasis.mono {a : R} (h : LocalBasis F d s u) (ha : s ∣ a) :
    LocalBasis F d a u :=
  fun T _ _ ht => h T (isUnit_of_dvd_unit (map_dvd (algebraMap R T) ha) ht)

theorem exists_localTriple (f : R →+* ℂ) (h : ActualStablePowerPresentations F 2) :
    ∃ s : R, f s ≠ 0 ∧
      ∀ d, 2 ≤ d → d ≤ 4 → ∃ (r : ℕ) (u : Fin r → ringOf F), LocalBasis F d s u := by
  obtain ⟨a,ha,i,x,hx⟩ := exists_localBasis f h (le_refl 2)
  obtain ⟨b,hb,j,y,hy⟩ := exists_localBasis (d := 3) f h (by decide)
  obtain ⟨c,hc,k,z,hz⟩ := exists_localBasis (d := 4) f h (by decide)
  refine ⟨a * b * c,by rw [map_mul,map_mul]; exact mul_ne_zero (mul_ne_zero ha hb) hc,?_⟩
  intro d hd he
  interval_cases d
  · exact ⟨i,x,hx.mono (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)⟩
  · exact ⟨j,y,hy.mono (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩
  · exact ⟨k,z,hz.mono (dvd_mul_left _ _)⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
