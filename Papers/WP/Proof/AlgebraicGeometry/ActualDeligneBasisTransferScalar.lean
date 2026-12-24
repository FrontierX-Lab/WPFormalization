import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneBasisTransfer

/-! All bases specialize simultaneously under a map of algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T A B : Type} [CommRing R] [CommRing T] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra T B] {r s : ℕ}

theorem survives (x : Fin r → A) (y : Fin s → A)
    (hx : LinearIndependent R x)
    (h : Submodule.span R (Set.range x) = Submodule.span R (Set.range y))
    (a : R →+* T) (f : A →+* B)
    (he : ∀ c, f (algebraMap R A c) = algebraMap T B (a c))
    (U : Submodule T B)
    (hv : LinearIndependent T (fun i => f (y i)) ∧
      Submodule.span T (Set.range fun i => f (y i)) = U) :
    LinearIndependent T (fun i => f (x i)) ∧
      Submodule.span T (Set.range fun i => f (x i)) = U := by
  obtain ⟨M,hM⟩ := exists_records (x := x) (y := y) (R := R) (e := RingHom.id A)
    (fun j => by rw [← h]; exact Submodule.subset_span (Set.mem_range_self _))
  obtain ⟨N,hN⟩ := exists_records (x := y) (y := x) (R := R) (e := RingHom.id A)
    (fun j => by rw [h]; exact Submodule.subset_span (Set.mem_range_self _))
  have hi : N * M = 1 := (hM.comp hN (fun _ => rfl)).unique (Records.identity _) hx
  have hs := hM.specialize a f f (RingHom.id B) he rfl
  have ht := hN.specialize a f f (RingHom.id B) he rfl
  have ht' : N.map a * M.map a = 1 := by
    rw [← Matrix.map_mul, hi, Matrix.map_one]
    · exact map_zero _
    · exact map_one _
  exact ⟨hs.independent hv.1 ht', (le_antisymm hs.le_span ht.le_span).trans hv.2⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
