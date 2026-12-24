import Papers.WP.Proof.Critical.SupercriticalEndpoint.CapFillTopology
import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.Recognition

/-! The cap fill-back comparison in Appendix Q.2 on the original surface. -/

noncomputable section
set_option autoImplicit false

universe u v w

namespace WP.V5.CommonBoundary

open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open scoped ENNReal BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)} (f : Fin r → H.Primitive g n X)

private lemma physicalComponentRegion_mk (p : cutComplement A f) :
    physicalComponentRegion A f (ConnectedComponents.mk p) =
      Subtype.val '' connectedComponent p := by
  ext x
  constructor
  · rintro ⟨hx, he⟩
    exact ⟨⟨x, hx⟩, ConnectedComponents.coe_eq_coe'.mp he, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, ConnectedComponents.coe_eq_coe'.mpr hy⟩

private lemma frontier_component_of_side {s : Set (cutComplement A f)}
    {p : cutComplement A f} (hs : s ⊆ connectedComponent p)
    (hi : ∀ e, (A.model g n X).curves.trace (A.primitiveEquiv g n X (f e)) ⊆
      closure (Subtype.val '' s)) :
    ∀ e, (A.model g n X).curves.trace (A.primitiveEquiv g n X (f e)) ⊆
      frontier (physicalComponentRegion A f (ConnectedComponents.mk p)) := by
  rw [physicalComponentRegion_mk]
  intro e x hx
  refine ⟨closure_mono (image_mono hs) (hi e hx), ?_⟩
  intro hx'
  obtain ⟨y, _, rfl⟩ := interior_subset hx'
  exact y.property e hx

/-- On the same surface and with the same geodesics, filling the removed
caps preserves the common boundary and increases each side's area weakly.
The sets live in the actual cut complement, so the cap attachment circles
are included in the root and the caps, and the internal cut is absent. -/
theorem physical_common_boundary_fill_back {ι : Type*} [Finite ι]
    {left right : Set (cutComplement A f)} {cap : ι → Set (cutComplement A f)}
    (hl : IsConnected left) (hr : IsConnected right)
    (hlc : IsClosed left) (hrc : IsClosed right) (hd : Disjoint left right)
    (hc : ∀ i, IsConnected (cap i)) (hcc : ∀ i, IsClosed (cap i))
    (hcd : Pairwise fun i j => Disjoint (cap i) (cap j))
    (hattach : ∀ i, IsConnected (cap i ∩ (left ∪ right)))
    (hcover : left ∪ right ∪ (⋃ i, cap i) = univ)
    (hfront : ∀ e, let trace := (A.model g n X).curves.trace (A.primitiveEquiv g n X (f e))
      trace ⊆ closure (Subtype.val '' left) ∧ trace ⊆ closure (Subtype.val '' right)) :
    (∀ i, Xor (left ∩ cap i).Nonempty (right ∩ cap i).Nonempty) ∧
      PhysicalCommonBoundary A f ∧
      ∃ K L : ConnectedComponents (cutComplement A f), K ≠ L ∧
        (∀ M, M = K ∨ M = L) ∧
        ((A.model g n X).surface.area (Subtype.val '' left)).toReal ≤
          ((A.model g n X).surface.area (physicalComponentRegion A f K)).toReal ∧
        ((A.model g n X).surface.area (Subtype.val '' right)).toReal ≤
          ((A.model g n X).surface.area (physicalComponentRegion A f L)).toReal ∧
        ∀ u : ℝ, 0 ≤ u →
          (∑ e, H.length (f e)) ≤ u * ((A.model g n X).surface.area (Subtype.val '' left)).toReal →
          (∑ e, H.length (f e)) ≤ u * ((A.model g n X).surface.area (Subtype.val '' right)).toReal →
          ∀ M : ConnectedComponents (cutComplement A f),
            (∑ e, H.length (f e)) ≤ u *
              ((A.model g n X).surface.area (physicalComponentRegion A f M)).toReal := by
  obtain ⟨hone, p, q, hp, hq, hdis, hcomp⟩ :=
    filledSide_components hl hr hlc hrc hd hc hcc hcd hattach hcover
  have hpq : ConnectedComponents.mk p ≠ ConnectedComponents.mk q := by
    intro he
    exact disjoint_left.mp hdis mem_connectedComponent (ConnectedComponents.coe_eq_coe'.mp he)
  have hall (M : ConnectedComponents (cutComplement A f)) :
      M = ConnectedComponents.mk p ∨ M = ConnectedComponents.mk q := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe M
    have hx : x ∈ connectedComponent p ∪ connectedComponent q := by rw [hcomp]; trivial
    exact hx.imp ConnectedComponents.coe_eq_coe'.mpr ConnectedComponents.coe_eq_coe'.mpr
  have hlsub : left ⊆ connectedComponent p := by rw [hp]; exact subset_filledSide left cap
  have hrsub : right ⊆ connectedComponent q := by rw [hq]; exact subset_filledSide right cap
  have hcard : Nat.card (ConnectedComponents (cutComplement A f)) = 2 := by
    let sides : Bool → ConnectedComponents (cutComplement A f)
      | false => ConnectedComponents.mk p
      | true => ConnectedComponents.mk q
    have hinj : Function.Injective sides := by
      intro a b h
      cases a <;> cases b
      · rfl
      · exact (hpq h).elim
      · exact (hpq h.symm).elim
      · rfl
    have hsurj : Function.Surjective sides := by
      intro M
      rcases hall M with h | h
      · exact ⟨false, h.symm⟩
      · exact ⟨true, h.symm⟩
    simpa using (Nat.card_congr (Equiv.ofBijective sides ⟨hinj, hsurj⟩)).symm
  have area_mono {s t : Set (A.model g n X).surface.Point} (hst : s ⊆ t) :
      ((A.model g n X).surface.area s).toReal ≤ ((A.model g n X).surface.area t).toReal := by
    apply ENNReal.toReal_mono _ (MeasureTheory.measure_mono hst)
    apply ne_of_lt
    calc
      _ ≤ (A.model g n X).surface.area univ := MeasureTheory.measure_mono (subset_univ t)
      _ < ∞ := by rw [(A.model g n X).gauss_bonnet]; exact ENNReal.ofReal_lt_top
  have harea {s : Set (cutComplement A f)} {x : cutComplement A f}
      (hs : s ⊆ connectedComponent x) :
      ((A.model g n X).surface.area (Subtype.val '' s)).toReal ≤
        ((A.model g n X).surface.area
          (physicalComponentRegion A f (ConnectedComponents.mk x))).toReal := by
    rw [physicalComponentRegion_mk]
    exact area_mono (image_mono hs)
  refine ⟨hone, ⟨hcard, ?_⟩, ConnectedComponents.mk p, ConnectedComponents.mk q,
    hpq, hall, harea hlsub, harea hrsub, ?_⟩
  · intro e M
    rcases hall M with rfl | rfl
    · exact frontier_component_of_side A f hlsub (fun j => (hfront j).1) e
    · exact frontier_component_of_side A f hrsub (fun j => (hfront j).2) e
  · intro u hu hleft hright M
    rcases hall M with rfl | rfl
    · exact hleft.trans (mul_le_mul_of_nonneg_left (harea hlsub) hu)
    · exact hright.trans (mul_le_mul_of_nonneg_left (harea hrsub) hu)

end WP.V5.CommonBoundary
