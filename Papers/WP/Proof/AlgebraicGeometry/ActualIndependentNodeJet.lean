import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeCriterion

/-! Infinitesimal evaluation commutes with analytic lifts in the coefficient étale chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)


open Filter Forget.Fibre
open scoped _root_.Topology

variable {S T : Scheme.{0}} [IsAffine S] [IsAffine T] {d : ℕ}
    {s : Model d → Point S} {x : Model d} (hs : AnalyticPoints s x)

theorem point_comp {u : Model d → Point T} (hu : AnalyticPoints u x)
    (f : T ⟶ S) (h : ∀ᶠ y in 𝓝 x, u y ≫ f = s y) (v : Model d) :
    Jet.point hu v ≫ f = Jet.point hs v := by
  apply (cancel_mono S.toSpecΓ).mp
  rw [Jet.to_spec,Jet.to_spec]
  congr 1
  apply RingHom.ext
  intro a
  rw [Jet.read_comp,Jet.point_value,Jet.point_value]
  have he : (fun y => complexPointEval (u y) (f.appTop a)) =ᶠ[𝓝 x]
      (fun y => complexPointEval (s y) a) := by
    filter_upwards [h] with y hy
    rw [← hy]
    exact DFunLike.congr_fun (eval_comp f (u y)) a
  rw [he.eq_of_nhds,he.fderiv_eq]

theorem jet_element {R : Type} [CommRing R]
    (t : D ⟶ Spec (CommRingCat.of R)) (a : R) :
    pull t a = Jet.read t ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) := by
  have h' := Scheme.ΓSpecIso_inv_naturality (Spec.preimage t)
  rw [Spec.map_preimage] at h'
  have h : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      t.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of dual)).hom = Spec.preimage t := by
    rw [← Category.assoc,← h',Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact (ConcreteCategory.congr_hom h a).symm

theorem element {R : Type} [CommRing R]
    (t : k ⟶ Spec (CommRingCat.of R)) (a : R) :
    pull t a = complexPointEval t ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) := by
  have h' := Scheme.ΓSpecIso_inv_naturality (Spec.preimage t)
  rw [Spec.map_preimage] at h'
  have h : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      t.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = Spec.preimage t := by
    rw [← Category.assoc,← h',Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact (ConcreteCategory.congr_hom h a).symm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
