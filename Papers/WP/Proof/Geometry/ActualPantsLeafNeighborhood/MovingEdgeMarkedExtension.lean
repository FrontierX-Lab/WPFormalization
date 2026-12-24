import Papers.WP.Proof.Critical.ShortConfigurationRecordingActualCut
import Papers.WP.Proof.Local.PreassignedCut.AssignedFactory
import Papers.WP.Proof.External.MulticurveRestrictionGeometry

/-! The augmented physical multicurve is an actual Mirzakhani cut retaining
exactly the original marked cut by restriction to its original labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
universe u v w z

namespace WP.V5.Stage1.LeafNeighborhood
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical.ShortConfiguration WP.V5.PreassignedCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (RG : MulticurveRestrictionGeometry G H T)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
local notation "B" => A.model g n X
local notation "O" => physicalCut A X κ
include AC RG hκ

/-- A jointly disjoint physical augmentation defines a genuine refinement of
this very marked tuple, preserving its original cut orbit and coefficients' coordinates. -/
theorem moving_edge_actual_augmented_cut_restricts_to_marking
    (S : Finset (B).curves.Primitive) (hO : O ⊆ S)
    (hs : ∀ c ∈ S, SimpleTrace B c)
    (hd : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint ((B).curves.trace c) ((B).curves.trace d)) :
    ∃ (τ : Fin S.card → H.Primitive g n X) (p : T.Orbit g n S.card)
      (_hτ : T.orbitMem p X τ) (ι : Fin k ↪ Fin S.card),
      (∀ i, τ (ι i) = κ i) ∧
      (∀ δ, δ ∈ S ↔ ∃ i, A.primitiveEquiv g n X (τ i) = δ) ∧
      Nonempty ((T.cut p).Gluing ι (T.cut o)) ∧
      S.card = k + (S \ O).card ∧
      (∑ i, H.length (τ i)) = (∑ i, H.length (κ i)) + ∑ d ∈ S \ O, (B).curves.length d := by
  obtain ⟨τ,p,hτ,hLength,hCover⟩ := exists_actual_cut_of_geodesics A T AC X S hs hd
  let E := A.primitiveEquiv g n X
  have hInj : Function.Injective (fun i : Fin k => E (κ i)) := E.injective.comp (T.orbit_injective o X κ hκ)
  have hOld (i : Fin k) : E (κ i) ∈ O := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hIndex (i : Fin k) : ∃ j, τ j = κ i := by
    obtain ⟨j,hj⟩ := (hCover _).mp (hO (hOld i))
    exact ⟨j,E.injective hj⟩
  choose j hj using hIndex
  let ι : Fin k ↪ Fin S.card := ⟨j,fun i₀ i₁ he => (T.orbit_injective o X κ hκ)
    ((hj i₀).symm.trans (he ▸ hj i₁))⟩
  have hτκ : (fun i : Fin k => τ (ι i)) = κ := funext hj
  have hR : T.orbitMem (RG.restrictOrbit ι p) X κ := hτκ ▸ RG.orbitMem_restrict ι p X τ hτ
  have hOr : RG.restrictOrbit ι p = o := (T.orbit_partition X κ (T.orbit_injective o X κ hκ)
    (T.orbit_simple o X κ hκ) (T.orbit_disjoint o X κ hκ)).unique hR hκ
  have hG := RG.cut_restrict ι p
  rw [hOr] at hG
  refine ⟨τ,p,hτ,ι,hj,hCover,hG,?_,?_⟩
  · have hCard : (O).card = k := by
      change (Finset.univ.image (fun i : Fin k => E (κ i))).card = k
      rw [Finset.card_image_of_injective _ hInj,
        Finset.card_univ,Fintype.card_fin]
    have hs := Finset.card_sdiff_add_card_eq_card hO
    rw [hCard] at hs
    omega
  · rw [hLength]
    have hSum : (∑ d ∈ O,(B).curves.length d) = ∑ i, H.length (κ i) := by
      change (∑ d ∈ Finset.univ.image (fun i : Fin k => E (κ i)),(B).curves.length d) = _
      rw [Finset.sum_image hInj.injOn]
      exact Finset.sum_congr rfl (fun i _ => A.length_eq g n X (κ i))
    rw [←hSum,add_comm]
    exact (Finset.sum_sdiff hO).symm

/-- The new slots of the actual ordered extension have exactly the
physical sum of the new cuffs. The old labels are read back in their
original order, including when new and old numerical lengths coincide. -/
theorem moving_edge_actual_augmented_cut_ordered_new_slots
    (S : Finset (B).curves.Primitive) (hO : O ⊆ S)
    (hs : ∀ c ∈ S, SimpleTrace B c)
    (hd : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint ((B).curves.trace c) ((B).curves.trace d)) :
    let m := (S \ O).card
    ∃ (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m)) (τ : Fin (k+m) → H.Primitive g n X),
      T.orbitMem p X τ ∧ (∀ i, τ (ι i) = κ i) ∧ Nonempty ((T.cut p).Gluing ι (T.cut o)) ∧
      ((∑ e ∈ Finset.univ.filter (· ∉ range ι), H.length (τ e)) = ∑ e ∈ S \ O, (B).curves.length e) ∧
      (∀ d, d ∈ S \ O ↔ ∃ e ∉ range ι, A.primitiveEquiv g n X (τ e) = d) := by
  obtain ⟨τ,p,hp,ι,hread,hcover,hglue,hN,_⟩ :=
    moving_edge_actual_augmented_cut_restricts_to_marking A T AC RG o X κ hκ S hO hs hd
  let E := A.primitiveEquiv g n X
  let f (e : Fin S.card) := E (τ e)
  have hinj : Function.Injective f := E.injective.comp (T.orbit_injective p X τ hp)
  let L := Finset.univ.filter (· ∉ range ι)
  have hImage : L.image f = S \ O := by
    ext e
    simp only [L,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨(hcover _).mpr ⟨j,rfl⟩,?_⟩
      intro hj'
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj'
      exact hj ⟨i,hinj (by exact (congrArg E (hread i)).trans hi)⟩
    · rintro ⟨he,hOld⟩
      obtain ⟨j,rfl⟩ := (hcover _).mp he
      refine ⟨j,?_,rfl⟩
      rintro ⟨i,rfl⟩
      exact hOld (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(congrArg E (hread i)).symm⟩)
  have hSum : (∑ e ∈ L, H.length (τ e)) = ∑ e ∈ S \ O, (B).curves.length e := by
    rw [←hImage,Finset.sum_image hinj.injOn]
    exact Finset.sum_congr rfl (fun j _ => (A.length_eq g n X (τ j)).symm)
  let Witness (m : ℕ) :=
    ∃ (p : T.Orbit g n m) (ι : Fin k ↪ Fin m) (τ : Fin m → H.Primitive g n X),
      T.orbitMem p X τ ∧ (∀ i, τ (ι i) = κ i) ∧ Nonempty ((T.cut p).Gluing ι (T.cut o)) ∧
      ((∑ e ∈ Finset.univ.filter (· ∉ range ι), H.length (τ e)) = ∑ e ∈ S \ O, (B).curves.length e) ∧
      (∀ d, d ∈ S \ O ↔ ∃ e ∉ range ι, A.primitiveEquiv g n X (τ e) = d)
  have h : Witness S.card := by
    refine ⟨p,ι,τ,hp,hread,hglue,hSum,?_⟩
    intro d
    rw [← hImage]
    simp only [L,f,E,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  change Witness (k + (S \ O).card)
  rwa [← hN]

/-- The new slots of the actual ordered extension have exactly the
physical sum of the new cuffs. The old labels are read back in their
original order, including when new and old numerical lengths coincide. -/
theorem moving_edge_actual_augmented_cut_ordered_new_lengths
    (S : Finset (B).curves.Primitive) (hO : O ⊆ S)
    (hs : ∀ c ∈ S, SimpleTrace B c)
    (hd : ∀ c ∈ S, ∀ d ∈ S, c ≠ d → Disjoint ((B).curves.trace c) ((B).curves.trace d)) :
    let m := (S \ O).card
    ∃ (p : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m)) (τ : Fin (k+m) → H.Primitive g n X),
      T.orbitMem p X τ ∧ (∀ i, τ (ι i) = κ i) ∧ Nonempty ((T.cut p).Gluing ι (T.cut o)) ∧
      (∑ e ∈ Finset.univ.filter (· ∉ range ι), H.length (τ e)) = ∑ e ∈ S \ O, (B).curves.length e := by
  obtain ⟨p,ι,τ,hp,hread,hglue,hSum,_⟩ :=
    moving_edge_actual_augmented_cut_ordered_new_slots A T AC RG o X κ hκ S hO hs hd
  exact ⟨p,ι,τ,hp,hread,hglue,hSum⟩

end WP.V5.Stage1.LeafNeighborhood
