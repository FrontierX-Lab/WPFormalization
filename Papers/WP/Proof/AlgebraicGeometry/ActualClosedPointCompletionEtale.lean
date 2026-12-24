import Papers.WP.Proof.AlgebraicGeometry.ActualLocalFormalEtaleFromCompletion
import Mathlib.RingTheory.Etale.Locus

/-! A comparison of the actual local completions and residues supplies an
actual affine étale neighbourhood of the original closed point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
    [Algebra.FiniteType R S] (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime]

private abbrev A := Localization.AtPrime p
private abbrev B := Localization.AtPrime q

variable [Algebra (A p) (B q)] [IsScalarTower R (A p) (B q)]
    [IsLocalHom (algebraMap (A p) (B q))]
    [Algebra.IsSeparable (ResidueField (A p)) (ResidueField (B q))]

/-- The locally induced map is étale at the original point if its maximal-adic comparison
is an isomorphism. -/
theorem actualLocalCompletion_isEtaleAt
    (h : Function.Bijective (adicCompletionMap_of_map_le (algebraMap (A p) (B q))
      (maximalIdeal (A p)) (maximalIdeal (B q)) (map_maximalIdeal_le (algebraMap (A p) (B q))))) :
    Algebra.IsEtaleAt R q := by
  let S₀ := B q
  let R₀ := A p
  let _ : Algebra.EssFiniteType R S₀ := .comp R S S₀
  let _ : Algebra.EssFiniteType R₀ S₀ := .of_comp R R₀ S₀
  let _ : IsNoetherianRing S₀ := Algebra.EssFiniteType.isNoetherianRing R _
  let T := Algebra.EssFiniteType.subalgebra R₀ S₀
  let M := Algebra.EssFiniteType.submonoid R₀ S₀
  let _ : Algebra.FinitePresentation R₀ T :=
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  let _ : Algebra.FormallyEtale R₀ S₀ := actualLocalFormallyEtaleFromCompletion M h
  let _ : Algebra.FormallyEtale R R₀ := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  exact Algebra.FormallyEtale.comp R R₀ S₀

/-- Localizing the genuine finite presentation gives an actual affine étale chart containing
its original point. -/
theorem actualLocalCompletion_exists_etaleAway
    (h : Function.Bijective (adicCompletionMap_of_map_le (algebraMap (A p) (B q))
      (maximalIdeal (A p)) (maximalIdeal (B q)) (map_maximalIdeal_le (algebraMap (A p) (B q))))) :
    ∃ a ∉ q, Algebra.Etale R (Localization.Away a) := by
  let _ : Algebra.FinitePresentation R S :=
    (Algebra.FinitePresentation.of_finiteType).mp inferInstance
  let _ := actualLocalCompletion_isEtaleAt p q h
  exact Algebra.exists_etale_of_isEtaleAt (R := R) q

end WP.AlgebraicGeometry
