import Papers.WP.Proof.AlgebraicGeometry.ActualOpenExpansionOrder

/-! Move any omitted marking to the last position without changing the retained model. -/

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

omit [IsDomain V] [ValuationRing V] [IsFractionRing V L] in
theorem prepare (h : m ≤ n) (F : StableMarkedCurveFamily k g (n + 1))
    (i : Fin m ↪ Fin (n + 1))
    (hi : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F))
    (hiV : ModelExists V (actualStableSelectedMarks i F hi)) :
    ∃ (σ : Equiv.Perm (Fin (n + 1)))
      (hs : HasFiniteGeometricAutomorphisms
        (actualPrestableSelectedMarks Fin.castSuccEmb (relabelStableFamily F σ)))
      (h₀ : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks (Fin.castLEEmb h)
        (actualStableSelectedMarks Fin.castSuccEmb (relabelStableFamily F σ) hs))),
      ModelExists V (actualStableSelectedMarks (Fin.castLEEmb h)
        (actualStableSelectedMarks Fin.castSuccEmb (relabelStableFamily F σ) hs) h₀) := by
  let a := Fin.castLEEmb h
  obtain ⟨σ, hσ⟩ := reorder (a.trans Fin.castSuccEmb) i
  let j := Fin.castSuccEmb.trans σ.toEmbedding
  have hs := retain F i j a hσ hi
  have he : i = a.trans j := Function.Embedding.ext fun b => (hσ b).symm
  subst i
  exact ⟨σ, hs, hi, hiV⟩

omit [IsDomain V] [ValuationRing V] [IsFractionRing V L] in
theorem all_selected (F : StableMarkedCurveFamily k g n)
    (i : Fin n ↪ Fin n)
    (hi : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks i F))
    (hiV : ModelExists V (actualStableSelectedMarks i F hi)) :
    ModelExists V F := by
  let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.mp i.injective)
  exact undo_permutation F σ hiV

end OpenExpansion

end WP.AlgebraicGeometry.MarkedCurves
