import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilProjCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilConnected
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPointedFibre

/-! The numerical invariants of arbitrary field fibres of the table family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open PencilLift
attribute [local instance] standardGrading

variable {m r n : ℕ} {K : Type} [Field K]

def tableCoordinates [Algebra ℂ K] (a : param m r →ₐ[ℂ] K) : Coordinates (curve a) :=
  (standardFrame a).coordinates (variableAt_mem a false) (variableAt_mem a true)

def tableFrame [Algebra ℂ K] (a : param m r →ₐ[ℂ] K) :
    AffineFrame (ground a) (tableCoordinates a) (weight m r) none :=
  (standardFrame a).onProj (variableAt_mem a false) (variableAt_mem a true)

theorem field_frame {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {v : X ⟶ curve (universalParameter m r)}
    {b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (param m r))}
    (h : IsPullback v q (family m r) b) :
    ∃ C : Coordinates X, Nonempty (AffineFrame q C (weight m r) none) := by
  let u := (Spec.preimage b).hom
  let _ : Algebra ℂ K := (u.comp (algebraMap ℂ (param m r))).toAlgebra
  let a : param m r →ₐ[ℂ] K := { __ := u, commutes' := fun _ => rfl }
  obtain ⟨w, hw⟩ := actual_fibre m r a
  rw [show Spec.map (CommRingCat.ofHom a.toRingHom) = b from Spec.map_preimage b] at hw
  let e := h.isoPullback ≪≫ hw.isoPullback.symm
  have he : e.hom ≫ ground a = q := by
    rw [show e.hom = h.isoPullback.hom ≫ hw.isoPullback.inv from rfl, Category.assoc,
      hw.isoPullback_inv_snd, h.isoPullback_hom_snd]
  have H : IsPullback e.hom q (ground a) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  exact ⟨_, ⟨(tableFrame a).baseChange H⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
