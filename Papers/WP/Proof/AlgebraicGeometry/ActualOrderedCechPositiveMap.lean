import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleOrderedCechLift

/-! Functoriality of the actual ordered Čech complex under a coefficient
morphism, with transfer of positive exactness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.AffineH1

variable {X : TopCat.{0}} {R : Type} [CommRing R]
  {F G : TopCat.Sheaf (ModuleCat R) X} (φ : F ⟶ G)
  {m : ℕ} (U : Fin m → Opens X)

private abbrev T (n : ℕ) := {s : Fin (n + 1) → Fin m // StrictMono s}
private abbrev W {n : ℕ} (s : T (m := m) n) := ⨅ i, U (s.val i)

/-- The coefficient map of the original strictly ordered cochain terms
is computed on the actual open intersections. -/
def actualFiniteOrderedCechMap (n : ℕ) :
    (actualFiniteOrderedCechComplex F U).X n →ₗ[R] (actualFiniteOrderedCechComplex G U).X n where
  toFun z s := φ.hom.app (op (W U s)) (z s)
  map_add' x y := funext fun s => map_add (φ.hom.app (op (W U s))).hom (x s) (y s)
  map_smul' r x := funext fun s => map_smul (φ.hom.app (op (W U s))).hom r (x s)

set_option maxHeartbeats 1200000 in
-- The induced map is compared with each of the actual alternating restriction summands.
/-- The original coefficient maps commute with the actual differentials
in the original strictly ordered cochain complexes. -/
theorem actualFiniteOrderedCechMap_d (n : ℕ) (a : (actualFiniteOrderedCechComplex F U).X n) :
    actualFiniteOrderedCechMap φ U (n + 1) ((actualFiniteOrderedCechComplex F U).d n (n + 1) a) =
      (actualFiniteOrderedCechComplex G U).d n (n + 1) (actualFiniteOrderedCechMap φ U n a) := by
  funext s
  change φ.hom.app (op (W U s)) ((actualFiniteOrderedCechComplex F U).d n (n + 1) a s) = _
  rw [actualFiniteOrderedCechComplex_d_apply, actualFiniteOrderedCechComplex_d_apply]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  apply congrArg (((-1 : ℤ) ^ i.val) • ·)
  let t := (⟨s.val ∘ i.succAbove,s.property.comp (Fin.strictMono_succAbove i)⟩ : T (m := m) n)
  let H : W U s ≤ W U t := le_iInf fun j => iInf_le (fun l => U (s.val l)) (i.succAbove j)
  exact ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE H).op) (a t)

/-- A coefficient map bijective on every positive intersection term
transfers positive exactness to the target original Čech complex. -/
theorem actualOrderedCechPositiveExact_of_positiveBijective
    (hBij : ∀ (n : ℕ) (s : T (m := m) (n + 1)),
      Function.Bijective (φ.hom.app (op (W U s))))
    (hExact : actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex F U)) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex G U) := by
  let C := actualFiniteOrderedCechComplex F U
  let D := actualFiniteOrderedCechComplex G U
  let a (n : ℕ) := actualFiniteOrderedCechMap φ U n
  have ha (n) : Function.Bijective (a (n + 1)) := by
    let e (s : T (m := m) (n + 1)) :=
      LinearEquiv.ofBijective (φ.hom.app (op (W U s))).hom (hBij n s)
    exact (LinearEquiv.piCongrRight e).bijective
  intro n z
  constructor
  · intro hz
    obtain ⟨u,rfl⟩ := (ha n).surjective z
    have hu : C.d (n + 1) (n + 2) u = 0 := (ha (n + 1)).injective
      ((actualFiniteOrderedCechMap_d φ U (n + 1) u).trans (hz.trans (map_zero _).symm))
    obtain ⟨w,hw⟩ := (hExact n u).mp hu
    exact ⟨a n w, (actualFiniteOrderedCechMap_d φ U n w).symm.trans
      (congrArg (a (n + 1)) hw)⟩
  · rintro ⟨w,rfl⟩
    exact ConcreteCategory.congr_hom (D.d_comp_d n (n + 1) (n + 2)) w

end WP.AlgebraicGeometry.AffineH1
