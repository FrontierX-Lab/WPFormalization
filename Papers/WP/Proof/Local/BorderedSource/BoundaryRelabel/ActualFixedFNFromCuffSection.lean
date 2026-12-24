import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCentredFixedFN
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness

/-! A continuous section of actual internal cuff lengths and transitivity
of their true physical twists determine a classical fixed-length FN chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {E : ReferencePants R P g} {L : Fin n → ℝ}

local notation "I" => Fin (pantsDimension g n)
local notation "X" => BorderedWP.MarkedClass P L

/-- Apply the actual cuff motions once each in the fixed reference order. -/
def original_fixedCuffTwistWord (F : I → X × ℝ → X) (x : X) (t : I → ℝ) : X :=
  (List.finRange (pantsDimension g n)).foldl (fun z i => F i (z, t i)) x

private theorem physical_twist_word_coordinates {Y : Type*}
    (F : I → Y × ℝ → Y) (u : Y → I → ℝ)
    (hF : ∀ i y s, u (F i (y, s)) = fun j => u y j + if j = i then s else 0)
    (is : List I) (y : Y) (t : I → ℝ) (j : I) :
    u (is.foldl (fun z i => F i (z, t i)) y) j =
      u y j + (is.map fun i => if j = i then t i else 0).sum := by
  induction is generalizing y with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, hF, List.map_cons, List.sum_cons, add_assoc]

private theorem continuous_physical_twist_word {T Y : Type*} [TopologicalSpace T]
    [TopologicalSpace Y] {F : I → Y × ℝ → Y} (hF : ∀ i, Continuous (F i))
    (is : List I) {x : T → Y} (hx : Continuous x) {t : T → I → ℝ}
    (ht : ∀ i, Continuous fun p => t p i) :
    Continuous fun p => is.foldl (fun z i => F i (z, t p i)) (x p) := by
  induction is generalizing x with
  | nil => exact hx
  | cons i is ih => exact ih ((hF i).comp (hx.prodMk (ht i)))

/-- Local continuous sections suffice because the true transverse times
select one exact centered representative in each physical length fibre. -/
theorem exists_actual_fixed_FN_coordinates_of_local_cuff_sections
    (F : I → X × ℝ → X) (hF : ∀ i, Continuous (F i))
    (hRead : ∀ i (ρ τ : BorderedWP.MarkedRepresentation P L) t,
      BorderedWP.PhysicalTwistRelation E i ρ τ t →
        F i (BorderedWP.toMarkedClass ρ, t) = BorderedWP.toMarkedClass τ)
    (hExists : ∀ (ρ : BorderedWP.MarkedRepresentation P L) i t,
      ∃ τ, BorderedWP.PhysicalTwistRelation E i ρ τ t)
    (length : X → PositiveInternalCuffLengths g n) (hLength : Continuous length)
    (hActual : ∀ (ρ : BorderedWP.MarkedRepresentation P L) i,
      (length (BorderedWP.toMarkedClass ρ)).val i = physicalLength (ρ.val.hom (E.axis i).deck))
    (hLengthInvariant : ∀ i x t, length (F i (x, t)) = length x)
    (hLocal : ∀ ell : PositiveInternalCuffLengths g n,
      ∃ (U : Set (PositiveInternalCuffLengths g n)), IsOpen U ∧ ell ∈ U ∧
        ∃ s : U → X, Continuous s ∧ ∀ z : U, length (s z) = z.val)
    (hOrbit : ∀ x y, length x = length y → ∃ t, original_fixedCuffTwistWord F x t = y)
    (q : X → I → ℝ) (hq : Continuous q)
    (hCov : ∀ i x t, q (F i (x, t)) = fun j => q x j - if j = i then t else 0) :
    Nonempty (BorderedWP.ClassicalFNCoordinates E L) := by
  classical
  let u (x : X) (j : I) := -q x j
  have hu : Continuous u := continuous_pi fun j => ((continuous_apply j).comp hq).neg
  have hTwist (i : I) (x : X) (t : ℝ) :
      u (F i (x, t)) = fun j => u x j + if j = i then t else 0 := by
    funext j
    change -q (F i (x, t)) j = -q x j + _
    rw [hCov]
    ring
  have hFull (x : X) (t : I → ℝ) :
      u (original_fixedCuffTwistWord F x t) = fun j => u x j + t j := by
    funext j
    rw [original_fixedCuffTwistWord, physical_twist_word_coordinates F u hTwist,
      ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    simp
  have hFoldLength (x : X) (is : List I) (t : I → ℝ) :
      length (is.foldl (fun z i => F i (z, t i)) x) = length x := by
    induction is generalizing x with
    | nil => rfl
    | cons i is ih => rw [List.foldl_cons, ih, hLengthInvariant]
  let chart (x : X) : PositiveFNDomain g n := ⟨((length x).val, u x), (length x).property⟩
  let lift (x : X) (p : PositiveFNDomain g n) : X :=
    original_fixedCuffTwistWord F x (fun j => p.val.2 j - u x j)
  have hInject : Function.Injective chart := by
    intro x y he
    have hLen : length x = length y := by
      apply Subtype.ext
      exact congrArg (fun p : PositiveFNDomain g n => p.val.1) he
    have hU : u x = u y := congrArg (fun p : PositiveFNDomain g n => p.val.2) he
    obtain ⟨t, ht⟩ := hOrbit x y hLen
    obtain ⟨s, hs⟩ := hOrbit x x rfl
    have hZero (j : I) : s j = 0 := by
      have h := congrFun (hFull x s) j
      rw [hs] at h
      linarith
    have hEq (j : I) : t j = s j := by
      rw [hZero j]
      have h := congrFun (hFull x t) j
      rw [ht, hU] at h
      linarith
    rw [show t = s from funext hEq] at ht
    exact hs.symm.trans ht
  have hRight (p : PositiveFNDomain g n) (x : X) (hx : length x = positiveFNInternalLengths p) :
      chart (lift x p) = p := by
    apply Subtype.ext
    apply Prod.ext
    · change (length (original_fixedCuffTwistWord F _ _)).val = p.val.1
      rw [original_fixedCuffTwistWord, hFoldLength, hx]
      rfl
    · change u (original_fixedCuffTwistWord F _ _) = p.val.2
      rw [hFull]
      funext j
      ring
  have hSurject : Function.Surjective chart := by
    intro p
    obtain ⟨U, _, hp, s, _, hS⟩ := hLocal (positiveFNInternalLengths p)
    let z : U := ⟨positiveFNInternalLengths p, hp⟩
    exact ⟨lift (s z) p, hRight p (s z) (hS z)⟩
  let e₀ := Equiv.ofBijective chart ⟨hInject, hSurject⟩
  have hChartCont : Continuous chart :=
    ((continuous_subtype_val.comp hLength).prodMk hu).subtype_mk _
  have hLiftCont : Continuous e₀.symm := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨U, hU, hp, s, hs, hS⟩ := hLocal (positiveFNInternalLengths p)
    let V := positiveFNInternalLengths ⁻¹' U
    have hV : IsOpen V := hU.preimage continuous_positiveFNInternalLengths
    let b (z : V) : U := ⟨positiveFNInternalLengths z.val, z.property⟩
    have hb : Continuous b :=
      (continuous_positiveFNInternalLengths.comp continuous_subtype_val).subtype_mk _
    have hSection := hs.comp hb
    have hCon : Continuous (fun z : V => lift (s (b z)) z.val) := by
      apply continuous_physical_twist_word hF _ hSection
      intro j
      apply Continuous.sub
      · exact (continuous_apply j).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      · exact (continuous_apply j).comp (hu.comp hSection)
    have hOn : ContinuousOn e₀.symm V := by
      rw [continuousOn_iff_continuous_domRestrict]
      apply hCon.congr
      intro z
      apply e₀.injective
      exact (hRight z.val (s (b z)) (hS (b z))).trans (e₀.apply_symm_apply z.val).symm
    exact (hOn p hp).continuousAt (hV.mem_nhds hp)
  let e : X ≃ₜ PositiveFNDomain g n :=
    { toEquiv := e₀
      continuous_toFun := hChartCont
      continuous_invFun := hLiftCont }
  refine ⟨⟨?_, e, hActual, ?_⟩⟩
  · intro ρ i t
    obtain ⟨τ, hτ⟩ := hExists ρ i t
    exact ⟨τ, hτ, fun σ hσ => original_bordered_physical_twist_unique i ρ σ τ t hσ hτ⟩
  · intro ρ τ i t h
    change (chart (BorderedWP.toMarkedClass τ)).val = _
    rw [← hRead i ρ τ t h]
    exact Prod.ext (congrArg Subtype.val (hLengthInvariant i (BorderedWP.toMarkedClass ρ) t))
      (hTwist i (BorderedWP.toMarkedClass ρ) t)

/-- The actual fixed chart follows from one continuous length section,
transitivity within each physical length fibre, and the signed transverse
center time for the exact actual physical cuff actions. -/
theorem exists_actual_fixed_FN_coordinates_of_cuff_section
    (F : I → X × ℝ → X) (hF : ∀ i, Continuous (F i))
    (hRead : ∀ i (ρ τ : BorderedWP.MarkedRepresentation P L) t,
      BorderedWP.PhysicalTwistRelation E i ρ τ t →
        F i (BorderedWP.toMarkedClass ρ, t) = BorderedWP.toMarkedClass τ)
    (hExists : ∀ (ρ : BorderedWP.MarkedRepresentation P L) i t,
      ∃ τ, BorderedWP.PhysicalTwistRelation E i ρ τ t)
    (length : X → PositiveInternalCuffLengths g n) (hLength : Continuous length)
    (hActual : ∀ (ρ : BorderedWP.MarkedRepresentation P L) i,
      (length (BorderedWP.toMarkedClass ρ)).val i = physicalLength (ρ.val.hom (E.axis i).deck))
    (hLengthInvariant : ∀ i x t, length (F i (x, t)) = length x)
    (sectionMap : PositiveInternalCuffLengths g n → X) (hSection : Continuous sectionMap)
    (hSectionLength : ∀ ell, length (sectionMap ell) = ell)
    (hOrbit : ∀ x y, length x = length y → ∃ t, original_fixedCuffTwistWord F x t = y)
    (q : X → I → ℝ) (hq : Continuous q)
    (hCov : ∀ i x t, q (F i (x, t)) = fun j => q x j - if j = i then t else 0) :
    Nonempty (BorderedWP.ClassicalFNCoordinates E L) := by
  apply exists_actual_fixed_FN_coordinates_of_local_cuff_sections F hF hRead hExists length hLength
    hActual hLengthInvariant ?_ hOrbit q hq hCov
  intro ell
  exact ⟨univ, isOpen_univ, mem_univ ell, sectionMap ∘ Subtype.val,
    hSection.comp continuous_subtype_val, fun ell' => hSectionLength ell'.val⟩

end WP.V5.Local.BorderedSource
