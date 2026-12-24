import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkTestAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalWholeAffineMarkLine

/-! A local-ring valued point lies on the divisor exactly when it factors through a mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.MarkTest


open WP.Geometry.Prestable
local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {X S : Scheme.{0}} {A : Type} [CommRing A]

theorem evaluated_kernel (a : pt A ⟶ X) [QuasiCompact a] (U : X.affineOpens)
    (h : ⊤ ≤ a ⁻¹ᵁ U.val) :
    a.ker.ideal U = RingHom.ker (actualMarkedOpenEvaluation a U.val h) := by
  rw [a.ker_apply]
  unfold actualMarkedOpenEvaluation
  have hi : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.injective
  rw [CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ hi]
  unfold Scheme.Hom.appLE
  rw [CommRingCat.hom_comp]
  let e := (eqToIso (top_unique h)).op
  have he : (homOfLE h).op = e.inv := Subsingleton.elim _ _
  rw [he]
  apply (RingHom.ker_comp_of_injective _ _).symm
  exact (ConcreteCategory.bijective_of_isIso ((pt A).presheaf.mapIso e).inv).1

variable {g n : ℕ} (G : StableMarkedCurveFamily S g n)
local notation "C" => G.prestable.curve
local notation "s" => G.prestable.marks

theorem coprime (U : (C).affineOpens) :
    Pairwise fun i j => IsCoprime ((s i).ker.ideal U) ((s j).ker.ideal U) := by
  intro i j hij
  have hr (l : Fin n) : ((s l).ker.support : Set (C)) = Set.range (s l) := by
    let _ := stableMarked_section_isClosedImmersion G l
    rw [Scheme.Hom.support_ker, (s l).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : (s i).ker.support ⊓ (s j).ker.support = ⊥ := by
    apply SetLike.coe_injective
    change ((s i).ker.support : Set C) ∩ ((s j).ker.support : Set C) = ∅
    rw [hr i, hr j]
    exact Set.disjoint_iff_inter_eq_empty.mp (G.prestable.disjoint hij)
  have hk : (s i).ker ⊔ (s j).ker = ⊤ := by
    rw [← support_eq_bot_iff, support_sup, hd]
  exact Ideal.isCoprime_iff_sup_eq.mpr (congrArg (fun J : (C).IdealSheafData => J.ideal U) hk)

variable [G.prestable.curve.IsSeparated] [IsLocalRing A]

theorem test (a : pt A ⟶ C) [QuasiCompact a] (U : (C).affineOpens)
    (ha : ⊤ ≤ a ⁻¹ᵁ U.val) (t : Γ(C, U.val))
    (ht : (actualStableMarkingDivisorIdeal G).ideal U = Ideal.span {t}) :
    actualMarkedOpenEvaluation a U.val ha t = 0 ↔
      ∃ i, a = (a ≫ G.prestable.projection) ≫ s i := by
  let e := actualMarkedOpenEvaluation a U.val ha
  have he : a.ker.ideal U = RingHom.ker e := evaluated_kernel a U ha
  change t ∈ RingHom.ker e ↔ _
  rw [← Ideal.span_singleton_le_iff_mem, ← ht, actualStableMarkingDivisorIdeal_eq_iInf,
    ideal_iInf, iInf_apply]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := local_factor _ e (coprime G U) h
    let _ := stableMarked_section_isClosedImmersion G i
    have hl := kernel a ha (s i).ker (he.symm ▸ hi)
    let b := IsClosedImmersion.lift (s i) a hl
    have hb : b ≫ s i = a := IsClosedImmersion.lift_fac _ _ _
    refine ⟨i, ?_⟩
    rw [← hb, Category.assoc b, G.prestable.section_eq, Category.comp_id]
  rintro ⟨i, hi⟩
  rw [← he]
  apply le_trans (iInf_le _ i)
  apply ideal_mono
  exact (show (s i).ker ≤ ((a ≫ G.prestable.projection) ≫ s i).ker from
    Scheme.Hom.le_ker_comp _ _).trans_eq (congrArg Scheme.Hom.ker hi.symm)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.MarkTest
