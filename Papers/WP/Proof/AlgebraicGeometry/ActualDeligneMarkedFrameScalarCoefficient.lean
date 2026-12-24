import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFrameNormalizingUnit

/-! Scalar formula for a map between two marked conormal lines over affine schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Sections

variable {R D : Type} [CommRing R] [CommRing D]
    {M : (Spec (CommRingCat.of R)).Modules} {N : (Spec (CommRingCat.of D)).Modules}
    (t : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R))
    (a : (Scheme.Modules.pullback t).obj M ≅ N)

local notation "S" => Spec (CommRingCat.of R)
local notation "T" => Spec (CommRingCat.of D)

theorem vector_transport
    (x : unit (Spec (CommRingCat.of R)) ≅ M) (y : unit (Spec (CommRingCat.of D)) ≅ N)
    (V : Γ(M, ⊤) ≃ₗ[Γ(S, ⊤)] Γ(S, ⊤)) (W : Γ(N, ⊤) ≃ₗ[Γ(T, ⊤)] Γ(T, ⊤))
    (z : Γ(M, ⊤)) (hz : V z = 1) :
    let α := (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    let β := (Scheme.ΓSpecIso (CommRingCat.of D)).hom
    Spec.preimage t (α (V (x.hom.app ⊤ (1 : Γ(S, ⊤))))) *
        β (W (send t a.hom (U := ⊤) (V := ⊤) le_rfl z)) =
      β (unitIsoCoefficient (framePullback t x ≪≫ a ≪≫ y.symm)) *
        β (W (y.hom.app ⊤ (1 : Γ(T, ⊤)))) := by
  intro α β
  have hγ := Scheme.ΓSpecIso_naturality (Spec.preimage t)
  change (Spec.map (Spec.preimage t)).appTop ≫ β = α ≫ Spec.preimage t at hγ
  rw [Spec.map_preimage] at hγ
  have he := ConcreteCategory.congr_hom hγ (V (x.hom.app ⊤ (1 : Γ(S, ⊤))))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at he
  rw [← he, ← map_mul, ← map_mul]
  exact congrArg β (unit_transport t a.hom x y V W z hz)

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne
