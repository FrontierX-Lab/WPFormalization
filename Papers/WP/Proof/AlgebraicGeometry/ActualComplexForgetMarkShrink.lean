import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphFunction
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointTransport

/-! Refine an analytic parametrization into an affine spectrum on a chosen open. -/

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

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

namespace LocalRead


theorem shrink_spec {U : Scheme.{0}} [IsAffine U] {x : Model e} {a : Model e → Point U}
    (ha : AnalyticPoints a x) (T : U.Opens) (ht : a x (IsLocalRing.closedPoint ℂ) ∈ T) :
    ∃ (R : Type) (_ : CommRing R) (l : aff R ⟶ U) (b : Model e → Point (aff R)),
      Set.range l ⊆ T ∧ AnalyticPoints b x ∧ ∀ᶠ v in 𝓝 x, b v ≫ l = a v := by
  have hm : Set.range (a x) ⊆ Set.range T.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact ht
  let y := IsOpenImmersion.lift T.ι (a x) hm
  have hy : a x ≫ 𝟙 _ = y ≫ T.ι ≫ 𝟙 _ := by
    rw [Category.comp_id,Category.comp_id,IsOpenImmersion.lift_fac]
  obtain ⟨V,hV,l,r,b,hl,hb,he⟩ := immersed_lift (𝟙 _) (𝟙 _) T.ι ha
    (Eventually.of_forall fun v => ⟨a v,rfl⟩) y hy
  rw [Category.comp_id, Category.comp_id] at hl
  refine ⟨Γ(V,⊤), inferInstance, V.isoSpec.inv ≫ l, _, ?_, hb.comp V.isoSpec.hom, ?_⟩
  · rw [hl, ← Scheme.Opens.range_ι, ← Category.assoc]
    exact fun _ ⟨u,hu⟩ => ⟨_,hu⟩
  filter_upwards [he] with v hv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, hv]

end LocalRead

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
