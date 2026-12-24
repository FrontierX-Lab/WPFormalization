import Papers.WP.Proof.Local.ConformalWitness.OpenRootScreens.HyperbolicChordFibers
import Papers.WP.Proof.Local.ConformalWitness.Compact.TranslateCutoff

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.OpenRootScreens

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.ChordGerms WP.V5.Local.ConformalWitness.Compact
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- The literal original geodesic chord as its ORIGINAL root varies. -/
def movingChord (a : PSL2) (x : ℍ) (t : unitInterval) : ℍ := kleinSegment x (a • x) t

@[fun_prop] theorem continuous_movingChord (a : PSL2) :
    Continuous (fun p : ℍ × unitInterval => movingChord a p.1 p.2) := by
  have hT : Continuous (fun p : ℍ × unitInterval => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hk0 := continuous_klein.comp (continuous_fst : Continuous (fun p : ℍ × unitInterval => p.1))
  have hk1 := continuous_klein.comp ((isometry_smul ℍ a).continuous.comp
    (continuous_fst : Continuous (fun p : ℍ × unitInterval => p.1)))
  unfold movingChord kleinSegment
  apply kleinHomeomorph.symm.continuous.comp
  apply Continuous.subtype_mk
  exact ((continuous_const.sub hT).smul hk0).add (hT.smul hk1)

/-- A whole actual deck contact, including BOTH closed endpoints. -/
def movingContact (a b g : PSL2) (x : ℍ) : Prop :=
  ∃ s t : unitInterval, g • movingChord a x s = movingChord b x t

/-- Compact parameter projection proves closedness of the WHOLE contact
condition, without replacing it by a countable separation approximation. -/
theorem isClosed_movingContact (a b g : PSL2) : IsClosed {x | movingContact a b g x} := by
  let C : Set (ℍ × (unitInterval × unitInterval)) :=
    {p | g • movingChord a p.1 p.2.1 = movingChord b p.1 p.2.2}
  have hca : Continuous (fun p : ℍ × (unitInterval × unitInterval) =>
      movingChord a p.1 p.2.1) :=
    (continuous_movingChord a).comp (continuous_fst.prodMk continuous_snd.fst)
  have hcb : Continuous (fun p : ℍ × (unitInterval × unitInterval) =>
      movingChord b p.1 p.2.2) :=
    (continuous_movingChord b).comp (continuous_fst.prodMk continuous_snd.snd)
  have hc : IsClosed C := isClosed_eq ((isometry_smul ℍ g).continuous.comp hca) hcb
  have he : Prod.fst '' C = {x | movingContact a b g x} := by
    ext x
    constructor
    · rintro ⟨⟨y, s, t⟩, h, rfl⟩
      exact ⟨s, t, h⟩
    · rintro ⟨s, t, h⟩
      exact ⟨⟨x, s, t⟩, h, rfl⟩
  rw [← he]
  exact isClosedMap_fst_of_compactSpace C hc

/-- Actual PSL chord transport has a genuine endpoint-fixed ORIGINAL
parameter homeomorphism. Its graph is not an affine parameter guess. -/
theorem exists_chord_smul_homeomorph (g : PSL2) (p q : ℍ) (hpq : p ≠ q) :
    ∃ e : unitInterval ≃ₜ unitInterval, e 0 = 0 ∧ e 1 = 1 ∧
      (∀ t : unitInterval, kleinSegment (g • p) (g • q) (e t) = g • kleinSegment p q t) ∧
      ∀ t : unitInterval, g • kleinSegment p q (e.symm t) = kleinSegment (g • p) (g • q) t := by
  have hs : IsEmbedding (kleinSegment p q) :=
    (((continuous_kleinSegment p).comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
      (chord_injective hpq)).isEmbedding
  have htarget : Function.Injective (kleinSegment (g • p) (g • q)) :=
    chord_injective (fun h => hpq ((isometry_smul ℍ g).injective h))
  have ht : IsEmbedding (kleinSegment (g • p) (g • q)) :=
    (((continuous_kleinSegment (g • p)).comp (continuous_const.prodMk continuous_id)).isClosedEmbedding
      htarget).isEmbedding
  let Hs := ((isometry_smul ℍ g).isEmbedding.comp hs).toHomeomorph
  let Ht := ht.toHomeomorph
  have hr : range (fun t : unitInterval => g • kleinSegment p q t) =
      range (kleinSegment (g • p) (g • q)) := by
    rw [show (fun t : unitInterval => g • kleinSegment p q t) =
      (fun z : ℍ => g • z) ∘ kleinSegment p q from rfl, range_comp]
    exact chord_image_smul g p q
  let e := (Hs.trans (Homeomorph.setCongr hr)).trans Ht.symm
  have hg (t : unitInterval) : kleinSegment (g • p) (g • q) (e t) = g • kleinSegment p q t :=
    congrArg Subtype.val (Ht.apply_symm_apply ((Homeomorph.setCongr hr) (Hs t)))
  refine ⟨e, ?_, ?_, hg, ?_⟩
  · apply htarget
    exact (hg 0).trans ((congrArg (fun z : ℍ => g • z) (kleinSegment_zero p q)).trans
      (kleinSegment_zero (g • p) (g • q)).symm)
  · apply htarget
    exact (hg 1).trans ((congrArg (fun z : ℍ => g • z) (kleinSegment_one p q)).trans
      (kleinSegment_one (g • p) (g • q)).symm)
  · intro t
    have h := hg (e.symm t)
    simpa only [e.apply_symm_apply] using h.symm

/-- Reversing the true interval leaves the WHOLE actual chord image. -/
theorem kleinSegment_reverse_range (p q : ℍ) : range (kleinSegment p q) = range (kleinSegment q p) := by
  have hr (p q : ℍ) (t : unitInterval) : kleinSegment p q t ∈ range (kleinSegment q p) := by
    refine ⟨⟨1 - (t : ℝ), by constructor <;> linarith [t.property.1, t.property.2]⟩, ?_⟩
    apply klein_injective
    rw [klein_kleinSegment, klein_kleinSegment]
    module
  apply subset_antisymm
  · rintro z ⟨t, rfl⟩
    exact hr p q t
  · rintro z ⟨t, rfl⟩
    exact hr q p t

/-- Exact inverse-tail point image at EVERY moving original root. -/
theorem moving_inverse_tail_range (a : PSL2) (x : ℍ) :
    (fun z : ℍ => a⁻¹ • z) '' range (movingChord a x) = range (movingChord a⁻¹ x) := by
  unfold movingChord
  rw [chord_image_smul, inv_smul_smul, kleinSegment_reverse_range]

/-- Original endpoints, at every actual root. -/
theorem movingChord_zero (a : PSL2) (x : ℍ) : movingChord a x 0 = x := kleinSegment_zero _ _

theorem movingChord_one (a : PSL2) (x : ℍ) : movingChord a x 1 = a • x := kleinSegment_one _ _

/-- Freeness is derived from the ORIGINAL normal discrete/torsion-free group. -/
theorem actual_action_cancel (Gamma : SurfaceGroup) {g h : PSL2}
    (hg : g ∈ Gamma.val.group) (hh : h ∈ Gamma.val.group) (z : ℍ)
    (he : g • z = h • z) : g = h := by
  let := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Gamma.val.group Gamma.property.2
  have H : (⟨g, hg⟩ : Deck Gamma) = (⟨h, hh⟩ : Deck Gamma) :=
    IsCancelSMul.right_cancel _ _ z he
  exact congrArg Subtype.val H

/-- Every actual cross contact at the original root is one of FOUR literal
group words, including both loop incidences and all closed endpoints. -/
theorem cross_contact_word (Gamma : SurfaceGroup) {a b g : PSL2}
    (ha : a ∈ Gamma.val.group) (hb : b ∈ Gamma.val.group) (hg : g ∈ Gamma.val.group)
    (hf : BasedLoops.parameterFibers Gamma BasedLoops.crossAllowed a b)
    (hc : movingContact a b g UpperHalfPlane.I) :
    g = 1 ∨ g = b ∨ g = a⁻¹ ∨ g = b * a⁻¹ := by
  obtain ⟨s, t, he⟩ := hc
  have he' : BasedLoops.projectedSegment Gamma a s = BasedLoops.projectedSegment Gamma b t := by
    exact (projection_smul Gamma ⟨g, hg⟩ (movingChord a UpperHalfPlane.I s)).symm.trans
      (congrArg (projection Gamma) he)
  have hst := hf s t he'
  change (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) at hst
  obtain ⟨hs, ht⟩ := hst
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · left
    rw [hs, ht, movingChord_zero, movingChord_zero] at he
    exact actual_action_cancel Gamma hg Gamma.val.group.one_mem _ (by simpa only [one_smul] using he)
  · right; left
    rw [hs, ht, movingChord_zero, movingChord_one] at he
    exact actual_action_cancel Gamma hg hb _ he
  · right; right; left
    rw [hs, ht, movingChord_one, movingChord_zero] at he
    have H : g * a = 1 := actual_action_cancel Gamma (Gamma.val.group.mul_mem hg ha)
      Gamma.val.group.one_mem _ (by simpa only [mul_smul, one_smul] using he)
    calc
      g = (g * a) * a⁻¹ := by group
      _ = a⁻¹ := by rw [H, one_mul]
  · right; right; right
    rw [hs, ht, movingChord_one, movingChord_one] at he
    have H : g * a = b := actual_action_cancel Gamma (Gamma.val.group.mul_mem hg ha)
      hb _ (by simpa only [mul_smul] using he)
    calc
      g = (g * a) * a⁻¹ := by group
      _ = b * a⁻¹ := by rw [H]

/-- Every actual self contact is identity or an original adjacent endpoint
word; no untested deck or diagonal parameter is thrown away. -/
theorem self_contact_word (Gamma : SurfaceGroup) {a g : PSL2}
    (ha : a ∈ Gamma.val.group) (hg : g ∈ Gamma.val.group)
    (hf : BasedLoops.parameterFibers Gamma BasedLoops.selfAllowed a a)
    (hc : movingContact a a g UpperHalfPlane.I) : g = 1 ∨ g = a ∨ g = a⁻¹ := by
  obtain ⟨s, t, he⟩ := hc
  have he' : BasedLoops.projectedSegment Gamma a s = BasedLoops.projectedSegment Gamma a t := by
    exact (projection_smul Gamma ⟨g, hg⟩ (movingChord a UpperHalfPlane.I s)).symm.trans
      (congrArg (projection Gamma) he)
  have hst := hf s t he'
  change s = t ∨ (s, t) = (0, 1) ∨ (s, t) = (1, 0) at hst
  rcases hst with h | h | h
  · left
    rw [h] at he
    exact actual_action_cancel Gamma hg Gamma.val.group.one_mem _ (by simpa only [one_smul] using he)
  · right; left
    have hs : s = 0 := congrArg Prod.fst h
    have ht : t = 1 := congrArg Prod.snd h
    rw [hs, ht, movingChord_zero, movingChord_one] at he
    exact actual_action_cancel Gamma hg ha _ he
  · right; right
    have hs : s = 1 := congrArg Prod.fst h
    have ht : t = 0 := congrArg Prod.snd h
    rw [hs, ht, movingChord_one, movingChord_zero] at he
    have H : g * a = 1 := actual_action_cancel Gamma (Gamma.val.group.mul_mem hg ha)
      Gamma.val.group.one_mem _ (by simpa only [mul_smul, one_smul] using he)
    calc
      g = (g * a) * a⁻¹ := by group
      _ = a⁻¹ := by rw [H, one_mul]

/-- ONE actual finite FULL window controls all self/cross deck contacts
throughout a supplied actual compact root set. Finiteness is constructed
from whole original path images, not a new Wanted finite-catalogue field. -/
theorem exists_moving_contact_window (Gamma : SurfaceGroup) (a b : PSL2)
    (X : Set ℍ) (hX : IsCompact X) :
    ∃ N : ℕ, ∀ x ∈ X, ∀ g ∈ Gamma.val.group,
      movingContact a b g x ∨ movingContact a a g x ∨ movingContact b b g x →
        g ∈ (actualFullWindow Gamma N).atoms := by
  let Ka := (fun p : ℍ × unitInterval => movingChord a p.1 p.2) '' (X ×ˢ univ)
  let Kb := (fun p : ℍ × unitInterval => movingChord b p.1 p.2) '' (X ×ˢ univ)
  let K := Ka ∪ Kb
  have hKa : IsCompact Ka := (hX.prod isCompact_univ).image (continuous_movingChord a)
  have hKb : IsCompact Kb := (hX.prod isCompact_univ).image (continuous_movingChord b)
  have hK : IsCompact K := hKa.union hKb
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall UpperHalfPlane.I
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hbound : K ⊆ Metric.closedBall UpperHalfPlane.I (n : ℝ) :=
    fun z hz => (hr hz).trans hn.le
  have hmA (x : ℍ) (hx : x ∈ X) (t : unitInterval) : movingChord a x t ∈ K :=
    Or.inl ⟨(x, t), ⟨hx, mem_univ t⟩, rfl⟩
  have hmB (x : ℍ) (hx : x ∈ X) (t : unitInterval) : movingChord b x t ∈ K :=
    Or.inr ⟨(x, t), ⟨hx, mem_univ t⟩, rfl⟩
  refine ⟨2 * n, ?_⟩
  intro x hx g hg hcontact
  apply mem_full_window_of_collides Gamma n hbound hg
  rcases hcontact with h | h | h
  · obtain ⟨s, t, he⟩ := h
    exact ⟨_, hmA x hx s, he ▸ hmB x hx t⟩
  · obtain ⟨s, t, he⟩ := h
    exact ⟨_, hmA x hx s, he ▸ hmA x hx t⟩
  · obtain ⟨s, t, he⟩ := h
    exact ⟨_, hmB x hx s, he ▸ hmB x hx t⟩

end WP.V5.Local.ConformalWitness.OpenRootScreens
