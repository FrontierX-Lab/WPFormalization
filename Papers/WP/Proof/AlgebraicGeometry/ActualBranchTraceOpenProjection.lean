import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceClosedGeometry
/-! Properties of the two localized covering algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {A R U S B : Type} [CommRing A] [CommRing R] [CommRing S] [CommRing U] [CommRing B]
    [Algebra A U] [Algebra A R] [Algebra A B] [Algebra A S] [Algebra U S] [Algebra R S]
    [IsScalarTower A U S] [IsScalarTower A R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem down_local (M : Submonoid A) [IsLocalization M R] [Algebra.HasGoingDown A B] :
    Algebra.HasGoingDown R (R ⊗[A] B) := by
  let E := R ⊗[A] B
  let _ : Module.Flat B E := IsLocalization.flat E (Algebra.algebraMapSubmonoid B M)
  let _ : Algebra.HasGoingDown A E := Algebra.HasGoingDown.trans A B E
  constructor
  intro p hp Q hQ hlt
  have hle : p.under A ≤ Q.under A := by
    rw [← Ideal.under_under (B := R)]
    exact Ideal.comap_mono hlt.le
  obtain ⟨P,hP,hp',ho⟩ := Ideal.exists_ideal_le_liesOver_of_le Q hle
  refine ⟨P,hP,hp',⟨?_⟩⟩
  have hu : (P.under R).under A = p.under A := by
    rw [Ideal.under_under,P.over_def (p.under A)]
  rw [← IsLocalization.map_under M R p,← IsLocalization.map_under M R (P.under R),hu]

theorem open_reduced (M : Submonoid A) [IsLocalization M R] [IsReduced B] :
    IsReduced (R ⊗[A] B) :=
  isReduced_localizationPreserves (Algebra.algebraMapSubmonoid B M) (R ⊗[A] B) inferInstance

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
