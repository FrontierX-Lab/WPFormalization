import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFppfAffineChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLocalRecoveryLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSingleCoverOverlapIso
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFppfPrestack
import Papers.WP.Proof.AlgebraicGeometry.ActualPseudofunctorOverStack

/-! Fppf descent on the original stable marked families over general complex bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev M (g n : ℕ) := stableMarkedFamilyPseudofunctor g n

/-- Effective descent of the original stable marked families on every single faithfully
flat affine cover of finite presentation over a complex affine base. -/
abbrev ActualStableComplexAffineRecovery (g n : ℕ) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [Algebra ℂ R] [LocallyOfFinitePresentation (Spec.algebraMap R S)]
    (D : ActualStableSingleCoverData (Spec.algebraMap R S) g n),
    ∃ H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n,
      Nonempty (((M g n).toDescentData (fun _ : Unit => Spec.algebraMap R S)).obj H ≅ D)

variable {S : Scheme.{0}} {g n : ℕ} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (C : S.Cover.{w} Scheme.fppfPrecoverage) (D : (M g n).DescentData C.f)
    (recover : ActualStableComplexAffineRecovery g n)

private abbrev liftIndex {z : S} (A : ActualComplexFppfAffineChart C z) :
    ActualStableLiftIndex C.f A.base :=
  ⟨Spec (CommRingCat.of A.B), A.member, Spec.algebraMap A.R A.B, A.chart, A.comm⟩

include recover in
private theorem liftAt {z : S} (A : ActualComplexFppfAffineChart C z) :
    ∃ H : StableMarkedCurveFamily (Spec (CommRingCat.of A.R)) g n,
      Nonempty (ActualStableCoverLift D A.base H) := by
  let i := liftIndex C A
  let D' := actualStableDatumOneLift A.base D i
  obtain ⟨H, ⟨e⟩⟩ := recover A.R A.B D'
  have hu : Flat i.base ∧ Surjective i.base :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap A.R A.B))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr A.ff)
  let : Flat i.base := hu.1
  let : Surjective i.base := hu.2
  let : LocallyOfFinitePresentation i.base := A.lfp
  exact ⟨H, ⟨actualStableCoverLiftOfOneFppf A.base D H i e⟩⟩

include p recover

/-- Effective single-affine recovery gives effective descent on any original complex fppf
cover, with all specified overlap isomorphisms. -/
theorem exists_actualStableComplexFppfRecovery_of_affineRecovery :
    ∃ G : StableMarkedCurveFamily S g n, Nonempty (((M g n).toDescentData C.f).obj G ≅ D) := by
  classical
  let A (z : S) := Classical.choice (exists_actualComplexFppfAffineChart p C z)
  let X (z : S) := Spec (CommRingCat.of (A z).R)
  let q (z : S) : X z ⟶ S := (A z).base
  let U : S.OpenCover.{0} := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) S X q
    (fun z => ⟨z, (A z).covers⟩) (fun z => (A z).isOpen)
  choose H hH using fun z => liftAt C D recover (A z)
  let L (z : S) := Classical.choice (hH z)
  exact exists_actualStableMarkedRecovery_of_zariskiLocalLifts
    (Precoverage.generate_mem_toGrothendieck C.mem₀) q D H L U.mem_grothendieckTopology

/-- On every original fppf cover the stable marked descent functor is an equivalence. -/
theorem actualStableComplexFppfCover_isEquivalence_of_affineRecovery :
    ((M g n).toDescentData C.f).IsEquivalence := by
  let h := stableMarkedFppfToDescentDataFullyFaithful (g := g) (n := n) C
  let := h.full
  let := h.faithful
  let : ((M g n).toDescentData C.f).EssSurj :=
    ⟨fun E => exists_actualStableComplexFppfRecovery_of_affineRecovery p C E recover⟩
  exact {}

/-- On the stated bases, every covering sieve for the original fppf topology is effective. -/
theorem actualStableComplex_isStackFor_fppf_of_affineRecovery
    (R : Sieve S) (hR : R ∈ Scheme.fppfTopology S) : (M g n).IsStackFor R.arrows := by
  let : (M g n).IsPrestack Scheme.fppfTopology := stableMarkedFamily_isPrestack_fppf g n
  let : Scheme.fppfPrecoverage.HasIsos :=
    ⟨fun f => Scheme.Hom.singleton_mem_fppfPrecoverage f⟩
  change R ∈ Scheme.fppfPrecoverage.toGrothendieck S at hR
  rw [← Scheme.fppfPrecoverage.toGrothendieck_toPretopology_eq_toGrothendieck] at hR
  obtain ⟨Q, hQ, h⟩ := hR
  change Q ∈ Scheme.fppfPrecoverage.coverings S at hQ
  have hstack : (M g n).IsStackFor Q := by
    obtain ⟨V, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hQ
    rw [Pseudofunctor.isStackFor_ofArrows_iff]
    exact actualStableComplexFppfCover_isEquivalence_of_affineRecovery p V recover
  exact Pseudofunctor.IsStackFor.of_le (M g n) hstack (J := Scheme.fppfTopology)
    (Precoverage.generate_mem_toGrothendieck hQ) h

end WP.AlgebraicGeometry.MarkedCurves

end

/-! The actual stable marked family stack on the big fppf site over the complex point. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Restrict the original marked family pseudofunctor to complex schemes, keeping
the original pullback along the underlying morphism of each arrow in the slice. -/
abbrev actualStableComplexMarkedFamilyPseudofunctor (g n : ℕ) :=
  actualPseudofunctorOver (stableMarkedFamilyPseudofunctor g n) (Spec (CommRingCat.of ℂ))

/-- Effective single-affine recovery gives the fppf stack of the same original marked families
on the complex slice site. -/
theorem actualStableComplexMarkedFamily_isStack_of_affineRecovery (g n : ℕ)
    (recover : ActualStableComplexAffineRecovery g n) :
    (actualStableComplexMarkedFamilyPseudofunctor g n).IsStack
      (Scheme.fppfTopology.over (Spec (CommRingCat.of ℂ))) :=
  actualPseudofunctorOver_isStack (stableMarkedFamilyPseudofunctor g n) _ _
    fun p R hR => actualStableComplex_isStackFor_fppf_of_affineRecovery p recover R hR

end WP.AlgebraicGeometry.MarkedCurves

end
