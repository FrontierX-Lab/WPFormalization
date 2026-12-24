import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetGraphRestrict

/-! Affine neighbourhoods on which the graph comparison is an isomorphism. -/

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


namespace Graph

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {i : Index Z}
    {x : Model d} {C : StableMarkedCurveFamily k g n}
    {u : P.curve (F.onIndex i) x ⟶ C}
    {U : Scheme.{0}} {m : U ⟶ (F i).chart.W} {b : U ⟶ k}
    (G : Graph F i u m b)

theorem fixed {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (h : F.onChart i z = x)
    (a : k ⟶ U) (ha : a ≫ m = (F i).point z) (hb : a ≫ b = 𝟙 _) :
    a ≫ G.s ≫ pullback.fst _ _ = (overPoint F i u hz h).point := by
  let l := pullback.lift (𝟙 _) (C.prestable.projection ≫ a)
    (show 𝟙 _ ≫ C.prestable.projection = (C.prestable.projection ≫ a) ≫ b by
      rw [Category.assoc,hb,Category.comp_id,Category.id_comp])
  have hl : l ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  have hp : l ≫ pullback.snd _ _ = C.prestable.projection ≫ a := pullback.lift_snd _ _ _
  have hs := G.specialise hz h a ha l hl hp
  rw [← Category.assoc,← hs,Category.assoc,hl,Category.comp_id]


set_option maxHeartbeats 690000 in
-- Refine two opens simultaneously, keeping the actual rational point and Cartesian section.
include G in
theorem affine {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (h : F.onChart i z = x)
    (a : k ⟶ U) (ha : a ≫ m = (F i).point z) (hb : a ≫ b = 𝟙 _)
    (V : C.prestable.curve.Opens) (hV : ⊤ ≤ (overPoint F i u hz h).point ⁻¹ᵁ V) :
    ∃ (R : Type) (_ : CommRing R) (w : aff R ⟶ U) (y : k ⟶ aff R)
      (D : Graph F i u (w ≫ m) (w ≫ b)), IsOpenImmersion w ∧ y ≫ w = a ∧
        D.tested ∧ ⊤ ≤ D.location ⁻¹ᵁ V := by
  let _ := reduced_piece Q i
  let A := Q.family i
  let _ : IsAffine (removed hr A).base := (Q i).affine
  let p := (removed hr A).family.prestable.projection
  let σ := mark hr A
  have hs : σ ≫ p = 𝟙 _ := mark_base hr A
  let _ := (removed hr A).family.prestable.proper
  let _ : IsClosedImmersion (σ ≫ p) := by rw [hs]; infer_instance
  let _ : IsClosedImmersion σ := IsClosedImmersion.of_comp _ p
  let c := IsLocalRing.closedPoint ℂ
  let l := m ≫ (F i).chart.span.left
  obtain ⟨W,hW,H⟩ := comparison_open p σ hs (l (a c))
  let t := G.s ≫ pullback.fst C.prestable.projection b
  let T := (l ⁻¹ᵁ W) ⊓ (t ⁻¹ᵁ V)
  have ht : a c ∈ T := by
    refine ⟨hW,?_⟩
    have he : a ≫ t = (overPoint F i u hz h).point := G.fixed hz h a ha hb
    have hh : ⊤ ≤ (a ≫ t) ⁻¹ᵁ V := he.symm ▸ hV
    exact hh (Set.mem_univ c)
  obtain ⟨_,⟨O,hO,rfl⟩,hc,hT⟩ := U.isBasis_affineOpens.exists_subset_of_mem_open ht T.isOpen
  let w := hO.fromSpec
  have hw : Set.range w ⊆ T := by rw [hO.range_fromSpec]; exact hT
  have hy : Set.range a ⊆ Set.range w := by
    rw [hO.range_fromSpec]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t c]
    exact hc
  let y := IsOpenImmersion.lift w a hy
  obtain ⟨D,he⟩ := G.pull w
  refine ⟨_,_,w,y,D,inferInstance,IsOpenImmersion.lift_fac _ _ _,?_,?_⟩
  · let _ := C.prestable.proper
    let q := pullback.snd C.prestable.projection (w ≫ b)
    let _ : IsClosedImmersion (D.s ≫ q) := by rw [show D.s ≫ q = _ from D.sec]; infer_instance
    let _ : IsClosedImmersion D.s := IsClosedImmersion.of_comp _ q
    apply H q D.s D.f _ D.sec D.cart D.square
    rintro _ ⟨x,rfl⟩
    exact (hw (Set.mem_range_self x)).1
  change ⊤ ≤ (D.s ≫ pullback.fst _ _) ⁻¹ᵁ V
  rw [he]
  exact fun x _ => (hw (Set.mem_range_self x)).2

end Graph

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
