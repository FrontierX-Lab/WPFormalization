import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CyclicFunnelPushIn
import Papers.WP.Proof.Geometry.ActualSimpleCollarEmbedding

/-! Paste the signed physical compression in the actual wide funnel
chart. The closed support and complete cyclic embedding are supplied by
the geometric wall construction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicCusps.PushIn

variable (Δ : Subgroup SL(2, ℝ)) (g : Δ)
  (hg : 2 < |Matrix.trace (g : SL(2, ℝ)).val|) (sign : ℝ) (hs : sign ≠ 0)

local notation "Z" => Subgroup.zpowers (g : SL(2, ℝ))
local notation "j" => cyclicInclusion Δ g
local notation "R" => fun q => sign * actualCyclicRadius Z g hg rfl q
local notation "W" b:max => Set.ofPred (fun q : OrbitSurface Z => b < R q)
local notation "S" b:max => Set.ofPred (fun q : OrbitSurface Z => b ≤ R q)
local notation "U" b:max => j '' W b
local notation "T" => j '' S 0

set_option maxHeartbeats 1800000 in
-- The ambient map is pasted on the fixed boundary of the actual closed support.
include hs in
/-- The actual collar motion preserves its closed support and the
complement of the open physical funnel at every time. -/
theorem actual_ambient_funnel_push_from_collar_preserving_core (d a : ℝ) (hda : d < a) (ha : a < 0)
    (hChart : IsOpenEmbedding (fun q : W d => j q.val))
    (hClosure : closure (U a) = j '' S a) :
    ∃ e : OrbitSurface Δ ≃ₜ ↥(Tᶜ),
      (∀ x, x ∉ U a → (e x).val = x) ∧
      (∀ x, (e x).val ∈ closure (U a) ↔ x ∈ closure (U a)) ∧
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id (OrbitSurface Δ))
        ⟨fun x => (e x).val,continuous_subtype_val.comp e.continuous⟩,
        (∀ t x, x ∉ U a → H (t,x) = x) ∧
        (∀ t x, x ∈ closure (U a) → H (t,x) ∈ closure (U a)) ∧
        ∀ t x, x ∉ U 0 → H (t,x) ∉ U 0 := by
  let b : S a → W d := fun q => ⟨q.val,hda.trans_le q.property⟩
  have hb : IsEmbedding b :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _)
      continuous_subtype_val IsEmbedding.subtypeVal
  let jS (q : S a) := j q.val
  have hjS : IsEmbedding jS := hChart.isEmbedding.comp hb
  have hRange : range jS = closure (U a) := by
    rw [hClosure]
    ext p
    exact ⟨fun ⟨q,hq⟩ => ⟨q.val,q.property,hq⟩,
      fun ⟨q,hq,hp⟩ => ⟨⟨q,hq⟩,hp⟩⟩
  let E : S a ≃ₜ closure (U a) := hjS.toHomeomorph.trans (Homeomorph.setCongr hRange)
  have hE (q : S a) : (E q).val = j q.val := rfl
  have hInside (q : S a) : R q.val < 0 ↔ (E q).val ∉ T := by
    rw [hE]
    constructor
    · rintro hq ⟨p,hp,he⟩
      have hpA : p ∈ S a := ha.le.trans hp
      have hEq : (⟨p,hpA⟩ : S a) = q := hjS.injective he
      exact (not_le_of_gt hq) (congrArg Subtype.val hEq ▸ hp)
    · intro hq
      exact lt_of_not_ge (fun hn => hq (mem_image_of_mem j hn))
  let L : {q : OrbitSurface Z | a ≤ R q ∧ R q < 0} ≃ₜ {q : S a | R q.val < 0} := {
    toFun := fun q => ⟨⟨q.val,q.property.1⟩,q.property.2⟩
    invFun := fun q => ⟨q.val.val,q.val.property,q.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let M : {q : closure (U a) | q.val ∉ T} ≃ₜ {q : OrbitSurface Δ | q ∈ closure (U a) ∧ q ∉ T} := {
    toFun := fun q => ⟨q.val.val,q.val.property,q.property⟩
    invFun := fun q => ⟨⟨q.val,q.property.1⟩,q.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let P := actualFunnelTailPushIn Z g hg rfl sign hs a ha
  let J := E.symm.trans (P.trans (L.trans ((E.subtype hInside).trans M)))
  have hOpen : IsOpen (U a) := (cyclicInclusion_isOpenMap Δ g) _
    (isOpen_lt continuous_const (continuous_const.mul (actualCyclicRadius_continuous Z g hg rfl)))
  have hContained : T ⊆ U a := image_mono (fun q hq => ha.trans_le hq)
  have hPoint (x : closure (U a)) : j (E.symm x).val = x.val :=
    (hE (E.symm x)).symm.trans (congrArg Subtype.val (E.apply_symm_apply x))
  have hInward (x : closure (U a)) (hx : x.val ∉ U a) : R (E.symm x).val = a :=
    le_antisymm (le_of_not_gt (fun h => hx (hPoint x ▸ mem_image_of_mem j h))) (E.symm x).property
  have hFix (x : closure (U a)) (hx : x.val ∉ U a) : (J x).val = x.val := by
    change j (P (E.symm x)).val = x.val
    rw [actualFunnelTailPushIn_fixed Z g hg rfl sign hs a ha _ (hInward x hx)]
    exact hPoint x
  let G := closedTailPushInHomeomorph (U a) T J hOpen hContained hFix
  refine ⟨G, fun x hx => tailForward_fixed (U a) T J hFix x hx,
    fun x => tailForward_mem_closure_iff (U a) T J x,?_⟩

  obtain ⟨H,hH,hInwardSide⟩ :=
    actual_funnel_tail_push_homotopy_preserving_core Z g hg rfl sign hs a ha
  let H' : C(unitInterval × closure (U a), OrbitSurface Δ) :=
    ⟨fun p => j (H (p.1,E.symm p.2)).val,
      (j).continuous.comp (continuous_subtype_val.comp (H.continuous_toFun.comp
        (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd))))⟩
  have hHfixed (t : unitInterval) (x : closure (U a)) (hx : x.val ∉ U a) :
      H' (t,x) = x.val := by
    change j (H (t,E.symm x)).val = x.val
    rw [hH t (E.symm x) (hInward x hx)]
    exact hPoint x
  classical
  let F (p : unitInterval × OrbitSurface Δ) : OrbitSurface Δ :=
    if h : p.2 ∈ closure (U a) then H' (p.1,⟨p.2,h⟩) else p.2
  let A : Set (unitInterval × OrbitSurface Δ) := Prod.snd ⁻¹' closure (U a)
  let B : Set (unitInterval × OrbitSurface Δ) := Prod.snd ⁻¹' (U a)ᶜ
  have hFA : ContinuousOn F A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hQ : Continuous (fun p : A => (p.val.1, (⟨p.val.2,p.property⟩ : closure (U a)))) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply (H'.continuous.comp hQ).congr
    intro p
    change H' (p.val.1,⟨p.val.2,p.property⟩) = F p.val
    have hp : p.val.2 ∈ closure (U a) := p.property
    simp only [F,dite_eq_left hp]
  have hFixed (t : unitInterval) (x : OrbitSurface Δ) (hx : x ∉ U a) : F (t,x) = x := by
    by_cases h : x ∈ closure (U a)
    · exact (dite_eq_left h).trans (hHfixed t ⟨x,h⟩ hx)
    · exact dite_eq_right h
  have hFB : ContinuousOn F B :=
    continuous_snd.continuousOn.congr (fun p hp => hFixed p.1 p.2 hp)
  have hF := hFA.union_of_isClosed hFB (isClosed_closure.preimage continuous_snd)
    (hOpen.isClosed_compl.preimage continuous_snd)
  have hCover : A ∪ B = univ := by
    ext p
    constructor
    · intro _
      exact mem_univ _
    · intro _
      rcases em (p.2 ∈ U a) with h|h
      · exact Or.inl (subset_closure h)
      · exact Or.inr h
  rw [hCover] at hF
  refine ⟨⟨⟨F,continuousOn_univ.mp hF⟩,?_,?_⟩,hFixed,?_,?_⟩
  · intro x
    by_cases hx : x ∈ closure (U a)
    · change F (0,x) = x
      simp only [F,dite_eq_left hx]
      change j (H (0,E.symm ⟨x,hx⟩)).val = x
      rw [H.apply_zero]
      exact hPoint ⟨x,hx⟩
    · exact dite_eq_right hx
  · intro x
    by_cases hx : x ∈ closure (U a)
    · change F (1,x) = tailForward (U a) T J x
      simp only [F,dite_eq_left hx,tailForward]
      change j (H (1,E.symm ⟨x,hx⟩)).val = j (P (E.symm ⟨x,hx⟩)).val
      rw [H.apply_one]
      rfl
    · change F (1,x) = tailForward (U a) T J x
      simp only [F,tailForward,dite_eq_right hx]

  · intro t x hx
    change F (t,x) ∈ closure (U a)
    rw [show F (t,x) = H' (t,⟨x,hx⟩) from dite_eq_left hx]
    have hMem : H' (t,⟨x,hx⟩) ∈ j '' S a :=
      ⟨(H (t,E.symm ⟨x,hx⟩)).val, (H (t,E.symm ⟨x,hx⟩)).property, rfl⟩
    have hSub : (j '' S a) ⊆ closure (U a) := by rw [hClosure]
    exact hSub hMem
  · intro t x hx
    change F (t,x) ∉ U 0
    by_cases h : x ∈ closure (U a)
    · let p := E.symm ⟨x,h⟩
      have hp : R p.val ≤ 0 := by
        apply le_of_not_gt
        intro he
        exact hx ⟨p.val,he,hPoint ⟨x,h⟩⟩
      have hTail : R (H (t,p)).val ≤ 0 := hInwardSide t p hp
      rw [show F (t,x) = H' (t,⟨x,h⟩) from dite_eq_left h]
      rintro ⟨q,hq,hEq⟩
      have hqS : q ∈ S a := ha.le.trans (le_of_lt (show 0 < R q from hq))
      have he : (⟨q,hqS⟩ : S a) = H (t,p) := hjS.injective hEq
      exact (not_lt_of_ge hTail) (congrArg Subtype.val he ▸ hq)
    · rw [show F (t,x) = x from dite_eq_right h]
      exact hx

include hs in
/-- Push the actual ambient surface into the complement of the closed
physical funnel, fixing the original points outside the wider support.
The homeomorphism on the closed support is read from the same cyclic chart. -/
theorem actual_ambient_funnel_push_from_collar (d a : ℝ) (hda : d < a) (ha : a < 0)
    (hChart : IsOpenEmbedding (fun q : W d => j q.val))
    (hClosure : closure (U a) = j '' S a) :
    ∃ e : OrbitSurface Δ ≃ₜ ↥(Tᶜ),
      (∀ x, x ∉ U a → (e x).val = x) ∧
      (∀ x, (e x).val ∈ closure (U a) ↔ x ∈ closure (U a)) ∧
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id (OrbitSurface Δ))
        ⟨fun x => (e x).val,continuous_subtype_val.comp e.continuous⟩,
        ∀ t x, x ∉ U a → H (t,x) = x := by
  obtain ⟨e,hFix,hPres,H,hFixed,_,_⟩ :=
    actual_ambient_funnel_push_from_collar_preserving_core Δ g hg sign hs d a hda ha hChart hClosure
  exact ⟨e,hFix,hPres,H,hFixed⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
