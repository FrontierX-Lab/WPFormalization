import Papers.WP.Proof.Critical.SupercriticalEndpoint.CapFillBack

/-! The ambient sets of the closed root and its caps supply the hypotheses
of the fill-back theorem in the subtype of the internal cut complement. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.CommonBoundary

open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open scoped BigOperators

universe u v w

/-- Transfer an ambient root partition, its cap attachments and its area
bounds to the corresponding filled cut of the same surface. -/
theorem physical_common_boundary_fill_ambient
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
    {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} (f : Fin r → H.Primitive g n X)
    {ι : Type*} [Finite ι] {root left right : Set (A.model g n X).surface.Point}
    {cap : ι → Set (A.model g n X).surface.Point}
    (hroot : left ∪ right = root ∩ cutComplement A f)
    (hl : IsConnected left) (hr : IsConnected right)
    (hlc : IsClosed ((Subtype.val : cutComplement A f → _) ⁻¹' left))
    (hrc : IsClosed ((Subtype.val : cutComplement A f → _) ⁻¹' right))
    (hd : Disjoint left right)
    (hc : ∀ i, IsConnected (cap i)) (hcc : ∀ i, IsClosed (cap i))
    (hcd : Pairwise fun i j => Disjoint (cap i) (cap j))
    (havoid : ∀ i, cap i ⊆ cutComplement A f)
    (hattach : ∀ i, IsConnected (cap i ∩ root))
    (hcover : root ∪ (⋃ i, cap i) = univ)
    (hfront : ∀ e, let trace := (A.model g n X).curves.trace (A.primitiveEquiv g n X (f e))
      trace ⊆ closure left ∧ trace ⊆ closure right)
    {u : ℝ} (hu : 0 ≤ u)
    (hlenL : (∑ e, H.length (f e)) ≤ u * ((A.model g n X).surface.area left).toReal)
    (hlenR : (∑ e, H.length (f e)) ≤ u * ((A.model g n X).surface.area right).toReal) :
    PhysicalCommonBoundary A f ∧
      ∀ M : ConnectedComponents (cutComplement A f),
        (∑ e, H.length (f e)) ≤ u *
          ((A.model g n X).surface.area (physicalComponentRegion A f M)).toReal := by
  let val : cutComplement A f → (A.model g n X).surface.Point := Subtype.val
  have himage {s : Set (A.model g n X).surface.Point} (hs : s ⊆ cutComplement A f) :
      val '' (val ⁻¹' s) = s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro h
      exact ⟨⟨x, hs h⟩, h, rfl⟩
  have hconn {s : Set (A.model g n X).surface.Point} (hs : s ⊆ cutComplement A f)
      (hc : IsConnected s) : IsConnected (val ⁻¹' s) := by
    refine ⟨?_, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    · obtain ⟨x, hx⟩ := hc.nonempty
      exact ⟨⟨x, hs hx⟩, hx⟩
    · rw [himage hs]
      exact hc.isPreconnected
  have hsub : left ∪ right ⊆ cutComplement A f := by
    rw [hroot]
    exact inter_subset_right
  have hlsub : left ⊆ cutComplement A f := subset_union_left.trans hsub
  have hrsub : right ⊆ cutComplement A f := subset_union_right.trans hsub
  have hcapRoot (i : ι) :
      (val ⁻¹' cap i) ∩ ((val ⁻¹' left) ∪ (val ⁻¹' right)) = val ⁻¹' (cap i ∩ root) := by
    rw [← preimage_union, hroot]
    ext x
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, x.property⟩⟩
  have hcover' : val ⁻¹' left ∪ val ⁻¹' right ∪ (⋃ i, val ⁻¹' cap i) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : val x ∈ root ∪ ⋃ i, cap i := by rw [hcover]; trivial
    rcases hx with hx | hx
    · have hmem : val x ∈ left ∪ right := by
        rw [hroot]
        exact ⟨hx, x.property⟩
      exact Or.inl hmem
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨_, hphysical, _, _, _, _, _, _, hratio⟩ :=
    physical_common_boundary_fill_back A f (hconn hlsub hl) (hconn hrsub hr) hlc hrc
      (hd.preimage val) (fun i => hconn (havoid i) (hc i))
      (fun i => (hcc i).preimage continuous_subtype_val) (fun i j hij => (hcd hij).preimage val)
      (fun i => hcapRoot i ▸ hconn (fun _ h => havoid i h.1) (hattach i)) hcover'
      (fun e => by rw [himage hlsub, himage hrsub]; exact hfront e)
  refine ⟨hphysical, hratio u hu ?_ ?_⟩
  · rw [himage hlsub]
    exact hlenL
  · rw [himage hrsub]
    exact hlenR

end WP.V5.CommonBoundary
