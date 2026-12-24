import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.Algebra.Group.Compact

/-! Finitely many names of deck elements on compact sets bound the marking
changes whose conjugating frames are confined to another compact set. -/

set_option autoImplicit false

open Set

namespace WP.V5.Local.BorderedSource

/-- The values of a marking change on a fixed finite generating set can
take values in finitely many sets only for finitely many marking changes. -/
theorem finite_automorphisms_of_generator_values {G : Type*} [Group G]
    (s : Set G) (hs : s.Finite) (hGen : Subgroup.closure s = ⊤)
    (W : s → Set G) (hW : ∀ w : s, (W w).Finite) :
    {a : MulAut G | ∀ w : s, a w.val ∈ W w}.Finite := by
  classical
  let A := {a : MulAut G | ∀ w : s, a w.val ∈ W w}
  let : Fintype s := hs.fintype
  let (w : s) : Fintype (W w) := (hW w).fintype
  let encode (a : A) (w : s) : W w := ⟨a.val w.val,a.property w⟩
  have hInj : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    have he : a.val.toMonoidHom = b.val.toMonoidHom :=
      MonoidHom.eq_of_eqOn_dense hGen (fun x hx => congrArg Subtype.val (congrFun hab ⟨x,hx⟩))
    exact MulEquiv.ext fun x => congrArg (fun f : G →* G => f x) he
  let : Finite A := Finite.of_injective encode hInj
  exact Set.toFinite A

/-- Uniform control of the actual deck words in compact target sets,
together with compact conjugating frames, gives finite original marking
changes across the two parameter sets. -/
theorem finite_automorphisms_of_compact_conjugating_frames
    {G H T U : Type*} [Group G] [Group.FG G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace U]
    (ρ : T → G →* H) (σ : U → G →* H) (X : Set T) (Y : Set U) (C : Set H)
    (hY : IsCompact Y) (hC : IsCompact C) (hEval : ∀ w : G, ContinuousOn (fun y => σ y w) Y)
    (hWords : ∀ K : Set H, IsCompact K → {w : G | ∃ x ∈ X, ρ x w ∈ K}.Finite) :
    {a : MulAut G | ∃ x ∈ X, ∃ y ∈ Y, ∃ c ∈ C,
      ∀ w : G, ρ x (a w) = c * σ y w * c⁻¹}.Finite := by
  obtain ⟨s,hGen,hs⟩ := Group.fg_iff.mp (show Group.FG G from inferInstance)
  let f (w : s) (cy : H × U) := cy.1 * σ cy.2 w.val * cy.1⁻¹
  have hCont (w : s) : ContinuousOn (f w) (C ×ˢ Y) := by
    have h : ContinuousOn (fun cy : H × U => σ cy.2 w.val) (C ×ˢ Y) :=
      (hEval w.val).comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact (continuous_fst.continuousOn.mul h).mul continuous_fst.inv.continuousOn
  let K (w : s) := f w '' (C ×ˢ Y)
  have hK (w : s) : IsCompact (K w) := (hC.prod hY).image_of_continuousOn (hCont w)
  let W (w : s) := {g : G | ∃ x ∈ X, ρ x g ∈ K w}
  refine (finite_automorphisms_of_generator_values s hs hGen W (fun w => hWords _ (hK w))).subset ?_
  rintro a ⟨x,hx,y,hy,c,hc,ha⟩ w
  exact ⟨x,hx,(c,y),⟨hc,hy⟩,(ha w.val).symm⟩

end WP.V5.Local.BorderedSource
