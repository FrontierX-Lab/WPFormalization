import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDualTest

/-! Moving one marked point infinitesimally on a fixed curve is nonconstant at the section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Jet

open PencilSlice

open Polynomial SepTree

def arrow : D ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  sp ((aeval (TrivSqZeroExt.inr 1 : dual)) : ℂ[X] →ₐ[ℂ] dual).toRingHom

theorem arrow_red : red ≫ arrow = value (0 : ℂ) := by
  rw [red,arrow,← sp_comp]
  apply congrArg sp
  apply Polynomial.ringHom_ext
  · intro c
    change quotient (aeval _ (C c)) = Polynomial.eval 0 (C c)
    rw [aeval_C,eval_C]
    rfl
  change quotient (aeval _ Polynomial.X) = Polynomial.eval 0 Polynomial.X
  rw [aeval_X,eval_X]
  rfl

theorem arrow_base : arrow ≫ axis ℂ = base := by
  rw [arrow,axis,sp,← Spec.map_comp,← CommRingCat.ofHom_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => aeval_C _ _))

theorem arrow_ne : arrow ≠ base ≫ value (0 : ℂ) := by
  intro h
  rw [arrow,base,Spec.algebraMap,value,← Spec.map_comp,← CommRingCat.ofHom_comp] at h
  have hh := DFunLike.congr_fun (sp_inj h) Polynomial.X
  change aeval (TrivSqZeroExt.inr 1 : dual) Polynomial.X =
    algebraMap ℂ dual (Polynomial.eval 0 Polynomial.X) at hh
  rw [aeval_X,eval_X,map_zero] at hh
  exact one_ne_zero (congrArg TrivSqZeroExt.snd hh)

theorem direction (F : StableMarkedCurveFamily k g n) (t : Fin n) :
    ∃ v : D ⟶ F.prestable.curve, red ≫ v = F.prestable.marks t ∧
      v ≫ F.prestable.projection = base ∧ v ≠ base ≫ F.prestable.marks t := by
  obtain ⟨E⟩ := EtaleAxis.marked F t
  obtain ⟨u,hu,he⟩ := lift E.coord arrow E.lift (arrow_red.trans E.zero.symm)
  refine ⟨u ≫ E.inc,?_,?_,?_⟩
  · rw [← Category.assoc,hu,E.fac]
  · rw [Category.assoc,← E.base,← Category.assoc,he,arrow_base]
  intro h
  have hu : u = base ≫ E.lift := (cancel_mono E.inc).mp
    (h.trans ((congrArg (base ≫ ·) E.fac.symm).trans (Category.assoc _ _ _).symm))
  apply arrow_ne
  rw [← he,hu,Category.assoc,E.zero]

open Moving

theorem moving (F : StableMarkedCurveFamily k g n) (t : Fin n) :
    ∃ y : D ⟶ V F t, red ≫ y = x F t ∧ y ≫ q F t = base ∧
      y ≫ Moving.a F t ≠ y ≫ (E F t).prestable.marks t := by
  obtain ⟨v,hv,hb,hn⟩ := direction F t
  obtain ⟨y,hy,he⟩ := stalk v (mark F t) hv
  have h : y ≫ q F t = base := by rw [q,← Category.assoc,he,hb]
  refine ⟨y,hy,h,?_⟩
  intro hu
  apply hn
  have hh := congrArg (· ≫ pullback.fst F.prestable.projection (q F t)) hu
  rw [Category.assoc,Category.assoc,show Moving.a F t ≫ _ = m F t from pullback.lift_fst _ _ _,
    show (E F t).prestable.marks t ≫ _ = _ from cartesianMarks_fst _ _ _ F.prestable.section_eq t,
    he,← Category.assoc,h] at hh
  exact hh

end Jet

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
