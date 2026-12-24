import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClopenPowerCover

/-! Maps on normalized components determine the compatible map on the coproduct. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale

namespace Surface
namespace Realizable

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X Y : Scheme.{0}}

variable [IsReduced X] [IsNoetherian X] (q : X ⟶ k₀) [LocallyOfFiniteType q]
  (hn : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
  {m : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent X)

local notation "N" => fun t => actualIntegralSchemeNormalization (actualReducedCurveComponent (e t))
local notation "π" => actualReducedCurveComponentNormalizationMap e
local notation "ν" j:max => Sigma.ι (N) j ≫ (π)
local notation "f₀" => Scheme.Hom.fromNormalization (actualGenericStalkCoproductMap X)
local notation "Z₀" => Scheme.Hom.normalization (actualGenericStalkCoproductMap X)
local notation "g₀" => actualNodalSingularι q
local notation "Σ₀" => actualNodalSingularScheme q
local notation "Ξ₀" => actualNodalNormalizedConductor q

include q e in
theorem factor_component (p : Point Z₀) :
    ∃ (j : Fin (m + 1)) (v : Point ((N) j)), v ≫ actualNormalizationComponentι q e j = p := by
  let t := IsLocalRing.closedPoint ℂ
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp
    ((actualNormalizationComponentι_iSup_opensRange q e).symm ▸ Opens.mem_top (p t))
  have h : Set.range p ⊆ Set.range (actualNormalizationComponentι q e j) := by
    rintro _ ⟨u,rfl⟩
    rw [Subsingleton.elim u t]
    exact hj
  exact ⟨j,IsOpenImmersion.lift _ p h,IsOpenImmersion.lift_fac _ _ _⟩

theorem factor_projection (j : Fin (m + 1)) :
    actualNormalizationComponentι q e j ≫ f₀ = ν j := by
  unfold actualNormalizationComponentι
  rw [← actualGenericStalkNormalization_componentsIso_over e q,Category.assoc,Iso.inv_hom_id_assoc]

theorem component_equations (a : ∀ j, (N) j ⟶ Y) (b : X ⟶ Y) :
    f₀ ≫ b = (actualGenericStalkNormalization_componentsIso e q).hom ≫ Sigma.desc a ↔
      ∀ j, (ν j) ≫ b = a j := by
  constructor
  · intro hb j
    rw [← factor_projection q e,Category.assoc,hb]
    unfold actualNormalizationComponentι
    rw [Category.assoc,Iso.inv_hom_id_assoc,Sigma.ι_comp_desc]
  intro ha
  rw [← actualGenericStalkNormalization_componentsIso_over e q,Category.assoc]
  apply congrArg (fun g => (actualGenericStalkNormalization_componentsIso e q).hom ≫ g)
  apply Sigma.hom_ext
  intro j
  rw [Sigma.ι_comp_desc,← Category.assoc]
  exact ha j

include hn hDim in
theorem conductor_glue (a : ∀ j, (N) j ⟶ Y)
    (ha : ∀ j k (p : Point ((N) j)) (r : Point ((N) k)),
      p ≫ (ν j) ≫ q = 𝟙 _ → r ≫ (ν k) ≫ q = 𝟙 _ → p ≫ (ν j) = r ≫ (ν k) →
      p ≫ a j = r ≫ a k) : ∃! b : X ⟶ Y, ∀ j, (ν j) ≫ b = a j := by
  let c := (actualGenericStalkNormalization_componentsIso e q).hom ≫ Sigma.desc a
  have hc : ∀ p r : Point Z₀,
      p ≫ f₀ ≫ q = 𝟙 _ → r ≫ f₀ ≫ q = 𝟙 _ → p ≫ f₀ = r ≫ f₀ → p ≫ c = r ≫ c := by
    intro p r hp hr he
    obtain ⟨j,u,rfl⟩ := factor_component q e p
    obtain ⟨k,v,rfl⟩ := factor_component q e r
    rw [Category.assoc,← Category.assoc (actualNormalizationComponentι q e j),
      factor_projection] at hp
    rw [Category.assoc,← Category.assoc (actualNormalizationComponentι q e k),
      factor_projection] at hr
    rw [Category.assoc,Category.assoc v,factor_projection,factor_projection] at he
    unfold actualNormalizationComponentι c
    simp only [Category.assoc,Iso.inv_hom_id_assoc,Sigma.ι_comp_desc]
    exact ha j k u v hp hr he
  obtain ⟨b,hb,hb'⟩ := descend_normalization q hn hDim e c hc
  exact ⟨b,(component_equations q e a b).mp hb,
    fun d hd => hb' d ((component_equations q e a d).mpr hd)⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
