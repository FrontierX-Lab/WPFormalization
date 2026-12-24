import Mathlib.RingTheory.MvPowerSeries.Ideal
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-! The closed-fibre coefficient reduction of an actual nodal power-series algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing

namespace WP.AlgebraicGeometry

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]

private abbrev coefficientReduction (ι : Type*) := MvPowerSeries.mapAlgHom (σ := ι) (Algebra.ofId R S)

private theorem coefficientReduction_surjective (h : Function.Surjective (algebraMap R S)) :
    Function.Surjective (coefficientReduction (R := R) (S := S) ι) := by
  intro f
  choose c hc using fun d : ι →₀ ℕ => h (MvPowerSeries.coeff d f)
  refine ⟨fun d => c d, ?_⟩
  ext d
  exact hc d

private def quotientReduction (I : Ideal (MvPowerSeries ι R)) :
    MvPowerSeries ι R →ₐ[R]
      MvPowerSeries ι S ⧸ I.map (coefficientReduction (R := R) (S := S) ι).toRingHom :=
  (Ideal.Quotient.mkₐ R _).comp (coefficientReduction (R := R) (S := S) ι)

private theorem quotientReduction_kernel (I : Ideal (MvPowerSeries ι R))
    (h : Function.Surjective (algebraMap R S)) (hfg : (RingHom.ker (algebraMap R S)).FG) :
    RingHom.ker (quotientReduction (S := S) I).toRingHom = I ⊔ (RingHom.ker (algebraMap R S)).map MvPowerSeries.C := by
  let f := coefficientReduction (R := R) (S := S) ι
  have hf : Function.Surjective f := coefficientReduction_surjective (ι := ι) h
  have hker : RingHom.ker f.toRingHom = (RingHom.ker (algebraMap R S)).map MvPowerSeries.C :=
    MvPowerSeries.ker_map_of_fg (algebraMap R S) hfg
  change RingHom.ker ((Ideal.Quotient.mk (I.map f.toRingHom)).comp f.toRingHom) = _
  rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective f.toRingHom hf, ← RingHom.ker_eq_comap_bot, hker]

/-- Coefficient reduction of a power-series presentation commutes with its quotient relations. -/
def powerSeriesQuotientCoefficientReduction (I : Ideal (MvPowerSeries ι R))
    (h : Function.Surjective (algebraMap R S)) (hfg : (RingHom.ker (algebraMap R S)).FG) :
    (MvPowerSeries ι R ⧸ (I ⊔ (RingHom.ker (algebraMap R S)).map MvPowerSeries.C)) ≃ₐ[R]
      (MvPowerSeries ι S ⧸ I.map (coefficientReduction (R := R) (S := S) ι).toRingHom) :=
  (Ideal.quotientEquivAlgOfEq R (quotientReduction_kernel I h hfg).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (Ideal.Quotient.mk_surjective.comp (coefficientReduction_surjective h)))

/-- The completed closed-fibre presentation is the ordinary residue-field node `xy = 0`. -/
def nodalPowerSeriesClosedFibreEquiv (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    (MvPowerSeries (Fin 2) A ⧸
      (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) A) * MvPowerSeries.X 1} ⊔
        (maximalIdeal A).map (algebraMap A (MvPowerSeries (Fin 2) A)))) ≃ₐ[A]
      (MvPowerSeries (Fin 2) (ResidueField A) ⧸
        Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ResidueField A)) * MvPowerSeries.X 1}) := by
  let I : Ideal (MvPowerSeries (Fin 2) A) := Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1}
  let f := coefficientReduction (R := A) (S := ResidueField A) (Fin 2)
  have hk : RingHom.ker (algebraMap A (ResidueField A)) = maximalIdeal A := ker_residue (R := A)
  have hI : I.map f.toRingHom = Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) (ResidueField A)) * MvPowerSeries.X 1} := by
    simp [I, f, Ideal.map_span, MvPowerSeries.mapAlgHom_apply]
  have e := powerSeriesQuotientCoefficientReduction (S := ResidueField A) I
    (IsLocalRing.residue_surjective (R := A)) (IsNoetherian.noetherian _)
  rw [hk] at e
  exact e.trans (Ideal.quotientEquivAlgOfEq A hI)

end WP.AlgebraicGeometry
