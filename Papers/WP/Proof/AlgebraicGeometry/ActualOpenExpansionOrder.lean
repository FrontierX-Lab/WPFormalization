import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionModel

/-! Match the order of any retained stable selection and restore omitted labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace OpenExpansion

variable {g n : ℕ}

variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L]

local notation "A" => Spec (CommRingCat.of V)
local notation "k" => Spec (CommRingCat.of L)
local notation "η" => Spec.algebraMap V L
local notation "o" => IsLocalRing.closedPoint V

open StableMarkedFamilyOver StableReal SepTree.Attach


variable {m : ℕ}

theorem reorder (i j : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ b, σ (i b) = j b := by
  classical
  let e := i.toEquivRange.symm.trans j.toEquivRange
  refine ⟨e.extendSubtype, fun b => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e (i b) (Set.mem_range_self _)]
  change j (i.toEquivRange.symm (i.toEquivRange b)) = j b
  rw [Equiv.symm_apply_apply]

variable {S : Scheme.{0}}

theorem retain {r : ℕ} (F : StableMarkedCurveFamily S g n)
    (i : Fin m ↪ Fin n) (j : Fin r ↪ Fin n) (a : Fin m ↪ Fin r)
    (h : ∀ b, j (a b) = i b)
    (hi : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F)) :
    HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks j F) := by
  have he : i = a.trans j := Function.Embedding.ext fun b => (h b).symm
  subst i
  intro K _ _ t
  let q := pullback.snd F.prestable.projection t
  let s := fibreMarks (actualPrestableSelectedMarks j F) t
  let u := fibreMarks (actualPrestableSelectedMarks (a.trans j) F) t
  let _ : Finite (MarkedFamilyIso q q u u) := hi K t
  let f : MarkedFamilyIso q q s s → MarkedFamilyIso q q u u :=
    fun e => ⟨e.iso, e.hom_over, fun l => e.marks (a l)⟩
  exact Finite.of_injective f fun _ _ he =>
    MarkedFamilyIso.ext_iso (congrArg (fun e : MarkedFamilyIso q q u u => e.iso) he)

theorem shorten (h : m ≤ n) (F : StableMarkedCurveFamily S g (n + 1))
    (i : Fin m ↪ Fin (n + 1))
    (hi : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F)) :
    ∃ (σ : Equiv.Perm (Fin (n + 1)))
      (hs : HasFiniteGeometricAutomorphisms
        (actualPrestableSelectedMarks Fin.castSuccEmb (relabelStableFamily F σ))),
      HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks (Fin.castLEEmb h)
        (actualStableSelectedMarks Fin.castSuccEmb (relabelStableFamily F σ) hs)) := by
  let a := Fin.castLEEmb h
  obtain ⟨σ, hσ⟩ := reorder (a.trans Fin.castSuccEmb) i
  let j := Fin.castSuccEmb.trans σ.toEmbedding
  refine ⟨σ, retain F i j a hσ hi, ?_⟩
  have he : i = a.trans j := Function.Embedding.ext fun b => (hσ b).symm
  rw [he] at hi
  exact hi

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
