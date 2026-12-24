import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeIntrinsic

/-! Point evaluation detects invertibility of the original contraction derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Derivative

variable {A B C D S T U V W X : Scheme.{0}}


theorem unit_iff (f : unit S ⟶ unit S) : IsUnit (unitCoefficient f) ↔ IsIso f := by
  have hinj : Function.Injective (unitCoefficient (C := S)) := by
    intro a b h
    ext U r
    rw [unitMapValue,unitMapValue,h]
  constructor
  · rintro ⟨u,hu⟩
    have he : (Scalars.multiplyIso S u).hom = f := hinj
      ((congrArg Units.val (unitIsoCoefficient_multiply u)).trans hu)
    rw [← he]
    infer_instance
  intro h
  exact (unitIsoCoefficient (asIso f)).isUnit

theorem value_iff (f : unit S ⟶ unit S) (x : Point S) :
    complexPointEval x (unitCoefficient f) ≠ 0 ↔ IsIso ((Scheme.Modules.pullback x).map f) := by
  let e := Scheme.ΓSpecIso (CommRingCat.of ℂ)
  let a := x.appTop (unitCoefficient f)
  have he : (e.inv.hom.comp e.hom.hom) a = a := ConcreteCategory.congr_hom e.hom_inv_id a
  have hf : e.hom.hom a ≠ 0 ↔ IsUnit a := by
    rw [← isUnit_iff_ne_zero]
    exact ⟨fun h => he ▸ (h.map e.inv.hom),fun h => h.map e.hom.hom⟩
  change e.hom.hom a ≠ 0 ↔ _
  rw [hf,show a = _ from (scalar_value x f).symm,unit_iff]
  let b := WP.Geometry.GlobalConormal.unitPullbackIso x
  change IsIso (b.inv ≫ (Scheme.Modules.pullback x).map f ≫ b.hom) ↔ _
  constructor
  · intro h
    have h' := IsIso.of_isIso_comp_left b.inv ((Scheme.Modules.pullback x).map f ≫ b.hom)
    exact IsIso.of_isIso_comp_right _ b.hom
  intro h
  infer_instance

end Derivative


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
