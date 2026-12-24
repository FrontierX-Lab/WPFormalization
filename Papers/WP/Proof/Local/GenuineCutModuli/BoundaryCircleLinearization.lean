import Papers.WP.Proof.Topology.Annulus.CircleHomeomorphIsotopy
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedEndDiskPermutation

/-! Arbitrary labelled cuff maps can be made signed linear in the actual
angular coordinates by changes supported in their given inward collars. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function _root_.Topology
open scoped unitInterval

namespace WP.Topology.RelativeHomeomorphGerm

/-- Change the inner angular parameter of a cylinder so the given circle
map becomes linear of its own sign. Its outer circle stays fixed. -/
theorem exists_signed_collar_linearization
    (L : ℝ) (hL : 0 < L) (f : AddCircle L ≃ₜ AddCircle L) :
    ∃ (s : ℤ) (H : AddCircle L × unitInterval ≃ₜ AddCircle L × unitInterval),
      (s = 1 ∨ s = -1) ∧
      (∀ p, (H p).2 = p.2) ∧
      (∀ x, H (x,1) = (x,1)) ∧
      ∀ x, f (H (x,0)).1 = s • x := by
  let : Fact (0 < L) := ⟨hL⟩
  let e : AddCircle L ≃ₜ UnitAddCircle := AddCircle.homeomorphAddCircle L 1 hL.ne' one_ne_zero
  let f₀ := e.symm.trans (f.trans e)
  obtain ⟨s,U,hs,hBij,hStart,hEnd⟩ :=
    WP.Topology.SimpleLoopPrimitive.circle_homeomorph_isotopy_id_or_reflection f₀
  let g (p : AddCircle L × unitInterval) := f.symm (e.symm (U (unitInterval.symm p.2,e p.1)))
  have hg : Continuous g :=
    f.symm.continuous.comp (e.symm.continuous.comp
      (U.continuous.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
        (e.continuous.comp continuous_fst))))
  have hB (t : unitInterval) : Bijective (fun z : AddCircle L => g (z,t)) :=
    f.symm.bijective.comp (e.symm.bijective.comp ((hBij (unitInterval.symm t)).comp e.bijective))
  let k (p : AddCircle L × unitInterval) := (g p,p.2)
  have hk : Bijective k := by
    constructor
    · rintro ⟨x,t⟩ ⟨y,v⟩ h
      have ht : t = v := congrArg Prod.snd h
      subst v
      have hxy : g (x,t) = g (y,t) := congrArg Prod.fst h
      exact Prod.ext ((hB t).injective hxy) rfl
    · rintro ⟨x,t⟩
      obtain ⟨y,hy⟩ := (hB t).surjective x
      exact ⟨(y,t),Prod.ext hy rfl⟩
  let H := (hg.prodMk continuous_snd).homeoOfEquivCompactToT2 (f := Equiv.ofBijective k hk)
  refine ⟨s,H,hs,fun _ => rfl,fun x => ?_,fun x => ?_⟩
  · change (f.symm (e.symm (U (unitInterval.symm 1,e x))),1) = (x,1)
    rw [unitInterval.symm_one,hStart]
    change (f.symm (e.symm (e (f (e.symm (e x))))),1) = (x,1)
    rw [e.symm_apply_apply,e.symm_apply_apply,f.symm_apply_apply]
  · change f (f.symm (e.symm (U (unitInterval.symm 0,e x)))) = s • x
    rw [unitInterval.symm_zero,hEnd,f.apply_symm_apply]
    have he : e (s • x) = s • e x :=
      map_zsmul (AddCircle.equivAddCircle L 1 hL.ne' one_ne_zero) s x
    rw [← he,e.symm_apply_apply]

/-- Realize the angular linearization while fixing the whole exterior of
the chosen strictly inward collar. -/
theorem exists_relative_collar_linearization {X : Type*} [TopologicalSpace X]
    (L : ℝ) (hL : 0 < L) (A U : Set X) (hA : IsClosed A) (hU : IsOpen U) (hSub : U ⊆ A)
    (c : AddCircle L × unitInterval ≃ₜ A)
    (hRadial : ∀ p : AddCircle L × unitInterval, (c p).val ∈ U ↔ p.2.val < 1)
    (h : AddCircle L ≃ₜ AddCircle L) :
    ∃ (s : ℤ) (G : X ≃ₜ X), (s = 1 ∨ s = -1) ∧ EqOn G id Uᶜ ∧
      ∀ x : AddCircle L, G (c (x,0)).val = (c (h.symm (s • x),0)).val := by
  obtain ⟨s,H,hs,hRad,hOne,hZero⟩ := exists_signed_collar_linearization L hL h
  let W := Uᶜ
  let D (i : Bool) := if i then A else W
  let E (i : Bool) : D i ≃ₜ D i :=
    match i with
    | false => Homeomorph.refl W
    | true => c.symm.trans (H.trans c)
  have hClosed (i : Bool) : IsClosed (D i) := by
    cases i with
    | false => exact hU.isClosed_compl
    | true => exact hA
  have hCover : (⋃ i, D i) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ U
    · exact mem_iUnion.mpr ⟨true,hSub hx⟩
    · exact mem_iUnion.mpr ⟨false,hx⟩
  have hFix (x : A) (hx : x.val ∈ W) : E true x = x := by
    let p := c.symm x
    have hp : (c p).val = x.val := congrArg Subtype.val (c.apply_symm_apply x)
    have h1 : p.2 = 1 := by
      apply Subtype.ext
      by_contra hne
      exact hx (hp ▸ (hRadial p).mpr (lt_of_le_of_ne p.2.property.2 hne))
    change c (H p) = x
    have hHp : H p = p := by
      obtain ⟨z,t⟩ := p
      change t = 1 at h1
      subst t
      exact hOne z
    rw [hHp,c.apply_symm_apply]
  have hFixInv (x : A) (hx : x.val ∈ W) : (E true).symm x = x := by
    apply (E true).injective
    rw [(E true).apply_symm_apply,hFix x hx]
  obtain ⟨G,hG⟩ := WP.Topology.PlanarRelativeJordanChange.glue_closed_homeomorphs
    D D hClosed hClosed hCover hCover E
    (fun i j x hi hj => by
      cases i <;> cases j
      · rfl
      · exact congrArg Subtype.val (hFix ⟨x,hj⟩ hi).symm
      · exact congrArg Subtype.val (hFix ⟨x,hi⟩ hj)
      · rfl)
    (fun i j x hi hj => by
      cases i <;> cases j
      · rfl
      · exact congrArg Subtype.val (hFixInv ⟨x,hj⟩ hi).symm
      · exact congrArg Subtype.val (hFixInv ⟨x,hi⟩ hj)
      · rfl)
  refine ⟨s,G,hs,fun x hx => hG false ⟨x,hx⟩,fun x => ?_⟩
  rw [hG true (c (x,0))]
  change (c (H (c.symm (c (x,0))))).val = _
  rw [c.symm_apply_apply]
  apply congrArg (fun q => (c q).val)
  have he := congrArg h.symm (hZero x)
  rw [h.symm_apply_apply] at he
  exact Prod.ext he (hRad (x,0))

/-- The independent signed corrections may be made simultaneously on the
whole original closed chamber when its actual inward collars are disjoint. -/
theorem exists_relative_finite_cuff_linearization {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (L : ι → ℝ) (hL : ∀ i, 0 < L i) (A U : ι → Set X)
    (hA : ∀ i, IsClosed (A i)) (hU : ∀ i, IsOpen (U i)) (hSub : ∀ i, U i ⊆ A i)
    (hDis : Pairwise fun i j => Disjoint (A i) (A j))
    (c : ∀ i, AddCircle (L i) × unitInterval ≃ₜ A i)
    (hRadial : ∀ i (p : AddCircle (L i) × unitInterval), (c i p).val ∈ U i ↔ p.2.val < 1)
    (h : ∀ i, AddCircle (L i) ≃ₜ AddCircle (L i)) :
    ∃ (s : ι → ℤ) (G : X ≃ₜ X),
      (∀ i, s i = 1 ∨ s i = -1) ∧ EqOn G id (⋃ i, A i)ᶜ ∧
      ∀ (i : ι) (x : AddCircle (L i)), G (c i (x,0)).val = (c i ((h i).symm (s i • x),0)).val := by
  classical
  choose s D hs hD hE using fun i =>
    exists_relative_collar_linearization (L i) (hL i) (A i) (U i) (hA i) (hU i)
      (hSub i) (c i) (hRadial i) (h i)
  obtain ⟨G,hOut,hIn⟩ := exists_homeomorph_matching_disjoint_supports A D hDis
    (fun i => (hD i).mono (compl_subset_compl.mpr (hSub i)))
  exact ⟨s,G,hs,hOut,fun i x => (hIn i (c i (x,0)).property).trans (hE i x)⟩

end WP.Topology.RelativeHomeomorphGerm
