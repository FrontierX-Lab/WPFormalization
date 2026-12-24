import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckConductorPlain

/-! Lift a holomorphic disk at a smooth point to its prescribed normalized component. -/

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

variable [IsReduced X] [IsNoetherian X] (q : X ⟶ k₀) [IsProper q]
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

open Filter _root_.Topology Brody
local notation "o" => IsLocalRing.closedPoint ℂ

include hn in
theorem normalized_plot {j : Fin (m + 1)} {a : ℂ → Point X} {z : ℂ}
    (p : Point ((N) j)) (ha : Plot a z) (hp : p ≫ (ν j) = a z)
    (hs : a z (o) ∈ q.smoothLocus) :
    ∃ b : ℂ → Point ((N) j), Plot b z ∧ b z = p ∧ ∀ᶠ w in 𝓝 z, b w ≫ (ν j) = a w := by
  obtain ⟨R,hR,i,hi,w,hw,hf⟩ := actualGenericStalkNormalization_smoothAffine_isIso q
    ((plain_locus_iff q hn _).mp hs)
  obtain ⟨u,hu⟩ := lift_at i (a z) ⟨w,hw⟩
  obtain ⟨c,hc,he⟩ := ha.lift i hu
  let d := inv (pullback.snd (f₀) i) ≫ pullback.fst (f₀) i
  let v := fun t => c t ≫ d
  have hv : Plot v z := ⟨_,inferInstance,d,c,hc,Eventually.of_forall fun _ => rfl⟩
  have hv' : ∀ᶠ t in 𝓝 z, v t ≫ (f₀) = a t := by
    filter_upwards [he] with t ht
    unfold v d
    rw [Category.assoc,Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc,ht]
  let r := actualNormalizationComponentι q e j
  have hr : p ≫ r = v z := by
    exact Brody.lift_iso (f₀) i _ (c z) (by
      unfold r
      rw [Category.assoc,factor_projection,hp,he.self_of_nhds])
  obtain ⟨T,hT,k,hk,y,hy⟩ := through p
  obtain ⟨b,hb,hb'⟩ := hv.lift (k ≫ r) (v := y) (by rw [← Category.assoc,hy,hr])
  refine ⟨fun t => b t ≫ k,⟨T,hT,k,b,hb,Eventually.of_forall fun _ => rfl⟩,?_,?_⟩
  · apply (cancel_mono r).mp
    rw [Category.assoc,hb'.self_of_nhds,hr]
  filter_upwards [hb',hv'] with t ht ht'
  have hbr : (b t ≫ k) ≫ r = v t := by rw [Category.assoc,ht]
  rw [← factor_projection q e,← Category.assoc]
  exact (congrArg (fun u => u ≫ (f₀)) hbr).trans ht'

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
