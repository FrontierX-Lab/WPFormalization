import Papers.WP.Proof.External.Classical.ActualRestrictionExtensionH1

/-!
# Dimension shifting for sheaves supported on a curve

On the support each nonempty open has a closed discrete complement.
The quotient of an injective presentation then satisfies the pointwise
extension criterion. This gives native H² vanishing on the ambient space.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.NefFoundations.NativeCuts

variable {X : TopCat.{0}}

/-- The sheaf is zero on every open outside C. -/
def SupportedOn (F : AdditiveSheaves X) (C : Set X) : Prop :=
  ∀ W : Opens X, (∀ z ∈ W, z ∉ C) → Subsingleton (F.obj.obj (op W))

/-- Every subset omitted by a nonempty relative open of C is closed
in the ambient space. -/
def ClosedComplementSubsets (C : Set X) : Prop :=
  ∀ U : Opens X, ∀ x ∈ U, x ∈ C → ∀ D : Set X, D ⊆ C \ U → IsClosed D

variable (S : ShortComplex (AdditiveSheaves X)) (h : S.ShortExact)
    {C : Set X} (hf : SupportedOn S.X₁ C)

include h hf in
private theorem unique_off_support (U : Opens X) (hu : ∀ z ∈ U, z ∉ C) :
    Function.Injective (S.g.hom.app (op U)) := by
  intro a b e
  have hz : S.g.hom.app (op U) (a - b) = 0 := by rw [map_sub, e, sub_self]
  obtain ⟨t, ht⟩ := exists_kernel_section S h U _ hz
  let _ := hf U hu
  exact sub_eq_zero.mp (ht.symm.trans
    ((congrArg (S.f.hom.app _) (Subsingleton.elim t 0)).trans (map_zero _)))

include h hf in
private theorem lift_off_support (U : Opens X) (hu : ∀ z ∈ U, z ∉ C)
    (s : S.X₃.obj.obj (op U)) : ∃ t : S.X₂.obj.obj (op U), S.g.hom.app (op U) t = s := by
  classical
  let : Epi S.g := h.epi_g
  choose V hv hx t ht using fun x : U => local_lift_at S.g U s x.property
  have hc : U ≤ iSup V := fun x hxu => Opens.mem_iSup.mpr ⟨⟨x, hxu⟩, hx _⟩
  have compat : TopCat.Presheaf.IsCompatible S.X₂.obj V t := by
    intro x y
    apply unique_off_support S h hf (V x ⊓ V y) (fun z hz => hu z (hv x hz.1))
    change S.g.hom.app _ (abRes S.X₂ inf_le_left (t x)) =
      S.g.hom.app _ (abRes S.X₂ inf_le_right (t y))
    rw [app_abRes, app_abRes, ht x, ht y, abRes_abRes, abRes_abRes]
  obtain ⟨a, ha, _⟩ := TopCat.Sheaf.existsUnique_gluing' S.X₂ V U
    (fun x => homOfLE (hv x)) hc t compat
  change ∀ x, abRes S.X₂ (hv x) a = t x at ha
  refine ⟨a, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext S.X₃.property
  intro x hxu
  let y : U := ⟨x, hxu⟩
  refine ⟨V y, hv y, hx y, ?_⟩
  change abRes S.X₃ _ (S.g.hom.app _ a) = abRes S.X₃ _ s
  rw [← app_abRes, ha y, ht y]

include h hf in
private theorem lift_after_shrinking (hc : IsClosed C) (hd : ClosedComplementSubsets C)
    (W : Opens X) (s : S.X₃.obj.obj (op W)) (x : X) (hx : x ∉ W) :
    ∃ D : Opens X, x ∈ D ∧ ∃ t : S.X₂.obj.obj (op (W ⊓ D)),
      S.g.hom.app (op (W ⊓ D)) t = abRes S.X₃ inf_le_left s := by
  classical
  by_cases hy : ∃ y : X, y ∈ W ∧ y ∈ C
  · obtain ⟨y, hw, hy⟩ := hy
    let : Epi S.g := h.epi_g
    obtain ⟨U, hu, hyu, a, ha⟩ := local_lift_at S.g W s hw
    let bad : Set X := {z | z ∈ W ∧ z ∈ C ∧ z ∉ U}
    have hbad := hd U y hyu hy bad (fun _ hz => ⟨hz.2.1, hz.2.2⟩)
    let D : Opens X := ⟨badᶜ, hbad.isOpen_compl⟩
    let E := W ⊓ D
    let R := E ⊓ U
    let V : Opens X := E ⊓ ⟨Cᶜ, hc.isOpen_compl⟩
    have hv : ∀ z ∈ V, z ∉ C := fun _ hv => hv.2
    have hcov : E ≤ R ⊔ V := by
      intro z hz
      by_cases hzc : z ∈ C
      · exact Or.inl ⟨hz, Classical.byContradiction fun hzu => hz.2 ⟨hz.1, hzc, hzu⟩⟩
      · exact Or.inr ⟨hz, hzc⟩
    let r := abRes S.X₂ (show R ≤ U from inf_le_right) a
    let e := abRes S.X₃ (show E ≤ W from inf_le_left) s
    have hr : S.g.hom.app (op R) r = abRes S.X₃ inf_le_left e := by
      unfold r e
      rw [app_abRes, ha, abRes_abRes, abRes_abRes]
    obtain ⟨b, hb⟩ := lift_off_support S h hf V hv (abRes S.X₃ (show V ≤ E from inf_le_left) e)
    refine ⟨D, fun hz => hx hz.1, glue_lifts S.g inf_le_left inf_le_left hcov e r b hr hb ?_⟩
    apply unique_off_support S h hf (R ⊓ V) (fun z hz => hv z hz.2)
    rw [app_abRes, hr, app_abRes S.g _ b, hb]
    simp only [abRes_abRes]
  · refine ⟨⊤, by trivial, ?_⟩
    exact lift_off_support S h hf (W ⊓ ⊤) (fun z hz hz' => hy ⟨z, hz.1, hz'⟩) _

include h hf in
/-- A quotient of a flasque sheaf by a sheaf supported on C admits
extension of a given section near any one missing point. -/
theorem quotient_extends [TopCat.Sheaf.IsFlasque S.X₂] (hc : IsClosed C)
    (hd : ClosedComplementSubsets C) : ExtendsAcrossPoints S.X₃ := by
  intro W s x hx
  obtain ⟨D, hxd, t, ht⟩ := lift_after_shrinking S h hf hc hd W s x hx
  have hh : Function.Surjective (abRes S.X₂ (inf_le_right : W ⊓ D ≤ D)) :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨v, hv⟩ := hh t
  refine ⟨D, S.g.hom.app (op D) v, hxd, ?_⟩
  rw [← app_abRes, hv, ht]

/-- Genuine native second cohomology vanishes by shifting to the quotient
of the first term of an injective resolution. -/
theorem curve_support_nativeH2_zero [NoetherianSpace X] [HasExt.{0} (AdditiveSheaves X)]
    (F : AdditiveSheaves X) (hc : IsClosed C) (hd : ClosedComplementSubsets C)
    (hs : SupportedOn F C) : Subsingleton (F.H 2) := by
  let T := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
    (cokernel.condition (Injective.ι F))
  have ht : T.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
  let hI : Injective T.X₂ := inferInstanceAs (Injective (Injective.under F))
  let _ : TopCat.Sheaf.IsFlasque T.X₂ := @additive_sheaf_isFlasque_of_injective X T.X₂ hI
  let _ := extension_nativeH1_zero T.X₃ (quotient_extends T ht hs hc hd)
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨u, hu⟩ := Sheaf.H.longSequence_exact₁ ht z (Subsingleton.elim _ 0) rfl
  rw [← hu, show u = 0 from Subsingleton.elim _ _, map_zero]

end WP.NefFoundations.NativeCuts
