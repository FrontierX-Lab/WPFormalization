import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalSpecialization

/-! The comparison unit on a normal patch gives an analytic germ on the actual landing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal Retained.Valuation Clutch.Contract
open ArbitraryLogarithmic SmoothingDensity ComplexEtale ComplexEtale.Forget Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {W : Scheme.{0}} {g n e : ℕ}
    {A : Family g (n + 1)} {B : Family g n}
    (D : Drop A.family) (C : MarkedChartSpan A.ground B.ground D.old B.family W)
    (x : TripleFrame B.family) (y : TripleFrame A.family)
    (a : unit A.base ≅ markedCotangent A.family 0)
    (P : LocalChart A.ground e)
    (w : Model e → Point W)
    (hr : 2 < 2 * g + n)
    (hA : Dense (good A.family : Set A.base))
    (hw : ∀ z ∈ P.domain, w z ≫ C.left = P.point z)
    (ha : ∀ z ∈ P.domain, AnalyticPoints w z)
theorem unit_analytic {R : Type} [CommRing R] {l : Model e → Point (pt R)} {z : Model e}
    (hl : AnalyticPoints l z) (b : Rˣ) :
    AnalyticAt ℂ (fun t => (Units.map (Spec.preimage (l t)).hom.toMonoidHom b).val) z := by
  have he (t : Model e) :
      (Units.map (Spec.preimage (l t)).hom.toMonoidHom b).val =
      complexPointEval (l t) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom b.val) := by
    have h := Scheme.ΓSpecIso_inv_naturality (Spec.preimage (l t))
    rw [Spec.map_preimage] at h
    have h' : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (l t).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = Spec.preimage (l t) := by
      rw [← Category.assoc,← h,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact (ConcreteCategory.congr_hom h' b.val).symm
  simp only [he]
  exact (show RegularNear _ z from hl).self_of_nhds _

def Reads (t : Model e) (b : ℂˣ) : Prop :=
  Calibrated D C (w t) (w t ≫ C.left) (w t ≫ C.right) x y a b

set_option maxHeartbeats 1300000 in
-- Construct a regular unit over the connected affine patch through the landing point.
include hr hA hw ha in
theorem germ [IsAffine W] [Etale C.left] (z : Model e) (hz : z ∈ P.domain) :
    ∃ b : Model e → ℂˣ, AnalyticAt ℂ (fun t => (b t).val) z ∧
      ∀ᶠ t in 𝓝 z, P.point t (IsLocalRing.closedPoint ℂ) ∈ good A.family →
        Reads (A := A) (B := B) D C x y a w t (b t) := by
  let _ := P.etale
  obtain ⟨V,hV⟩ := patch (C.left ≫ P.projection) (w z (IsLocalRing.closedPoint ℂ))
  have hs : Set.range (w z) ⊆ Set.range V.i := by
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact hV
  obtain ⟨l,hl⟩ := affine_lift V.i (ha z hz) (IsOpenImmersion.lift_fac _ _ hs)
  have hu : Safe (B := A.family) ((Spec.algebraMap V.R (FractionRing V.R)) ≫ V.i ≫ C.left) :=
    kept_generic hr A (V.i ≫ C.left) hA
  obtain ⟨b,hb⟩ := generic_coefficient D C V.i (V.i ≫ C.left) (V.i ≫ C.right)
    x y a hr rfl rfl hu
  refine ⟨fun t => Units.map (Spec.preimage (l t)).hom.toMonoidHom b,
    unit_analytic hl.analytic b,?_⟩
  filter_upwards [hl.projects,P.isOpen.mem_nhds hz] with t ht ht' h
  unfold Reads
  rw [← ht,Category.assoc,Category.assoc]
  apply specialize_unit D C V.i _ _ x y a hr rfl rfl hb (l t) (good A.family)
  · intro v hv
    exact Submersion.keeps (A := A) hr (good A.family).ι (good_smooth A.family) ⟨v,hv⟩
  rw [← Category.assoc,ht,hw _ ht']
  exact h

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
