import Papers.WP.Proof.External.Classical.ActualIsolatedSupportNativeH1
import Papers.WP.Proof.AlgebraicGeometry.InjectiveAdditiveSheafFlasque
import Mathlib.Topology.NoetherianSpace

/-!
# A local extension criterion for native first cohomology

A section over an open need only extend near one missing point at a time.
Apply the criterion to differences of lifts and enlarge their common
domain of definition. Noetherianity gives a maximal domain.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.NefFoundations.NativeCuts

variable {X : TopCat.{0}}

/-- Extend a section near an arbitrary point outside its domain. -/
def ExtendsAcrossPoints (F : AdditiveSheaves X) : Prop :=
  ∀ (U : Opens X) (s : F.obj.obj (op U)) (x : X), x ∉ U →
    ∃ (V : Opens X) (t : F.obj.obj (op V)), x ∈ V ∧
      abRes F (inf_le_left : U ⊓ V ≤ U) s = abRes F inf_le_right t

theorem local_lift_at {I Q : AdditiveSheaves X} (p : I ⟶ Q) [hep : Epi p]
    (U : Opens X) (s : Q.obj.obj (op U)) {x : X} (hx : x ∈ U) :
    ∃ V : Opens X, ∃ h : V ≤ U, x ∈ V ∧
      ∃ t : I.obj.obj (op V), p.hom.app (op V) t = abRes Q h s := by
  have hp := (TopCat.Sheaf.isLocallySurjective_iff_epi p).mpr hep
  obtain ⟨V, h, ⟨t, ht⟩, hv⟩ := (TopCat.Presheaf.isLocallySurjective_iff p.hom).mp hp U s x hx
  exact ⟨V, h, hv, t, ht⟩

/-- Two compatible section lifts over subopens glue as lifts. -/
theorem glue_lifts {I Q : AdditiveSheaves X} (p : I ⟶ Q)
    {W U V : Opens X} (hu : U ≤ W) (hv : V ≤ W) (hc : W ≤ U ⊔ V)
    (s : Q.obj.obj (op W)) (a : I.obj.obj (op U)) (b : I.obj.obj (op V))
    (ha : p.hom.app (op U) a = abRes Q hu s)
    (hb : p.hom.app (op V) b = abRes Q hv s)
    (he : abRes I (inf_le_left : U ⊓ V ≤ U) a = abRes I inf_le_right b) :
    ∃ t : I.obj.obj (op W), p.hom.app (op W) t = s := by
  let P : Bool → Opens X | false => U | true => V
  let r : ∀ i, I.obj.obj (op (P i)) | false => a | true => b
  have hP (i : Bool) : P i ≤ W := by
    cases i
    · exact hu
    · exact hv
  have hr (i : Bool) : p.hom.app (op (P i)) (r i) = abRes Q (hP i) s := by
    cases i
    · exact ha
    · exact hb
  have hcov : W ≤ iSup P := hc.trans (sup_le (le_iSup P false) (le_iSup P true))
  have compat : TopCat.Presheaf.IsCompatible I.obj P r := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact he
    · have he' := congrArg (abRes I (show V ⊓ U ≤ U ⊓ V by rw [inf_comm])) he
      rw [abRes_abRes, abRes_abRes] at he'
      exact he'.symm
    · rfl
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' I P W
    (fun i => homOfLE (hP i)) hcov r compat
  change ∀ i, abRes I (hP i) t = r i at ht
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext Q.property
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov hx)
  refine ⟨P i, hP i, hi, ?_⟩
  change abRes Q _ (p.hom.app _ t) = abRes Q _ s
  rw [← app_abRes, ht i, hr i]

private theorem enlarge_lift (S : ShortComplex (AdditiveSheaves X)) (h : S.ShortExact)
    (he : ExtendsAcrossPoints S.X₁) (s : S.X₃.obj.obj (op ⊤)) (U : Opens X)
    (a : S.X₂.obj.obj (op U)) (ha : S.g.hom.app (op U) a = abRes S.X₃ le_top s)
    {x : X} (hx : x ∉ U) :
    ∃ W : Opens X, U < W ∧
      ∃ t : S.X₂.obj.obj (op W), S.g.hom.app (op W) t = abRes S.X₃ le_top s := by
  let : Epi S.g := h.epi_g
  obtain ⟨V, hv, hxv, b, hb⟩ := local_lift_at S.g ⊤ s (show x ∈ (⊤ : Opens X) by trivial)
  have hz : S.g.hom.app (op (U ⊓ V))
      (abRes S.X₂ inf_le_left a - abRes S.X₂ inf_le_right b) = 0 := by
    rw [map_sub, app_abRes, app_abRes, ha, hb, abRes_abRes, abRes_abRes, sub_self]
  obtain ⟨c, hc⟩ := exists_kernel_section S h _ _ hz
  obtain ⟨D, d, hxd, hd⟩ := he (U ⊓ V) c x (fun hw => hx hw.1)
  let R := V ⊓ D
  let b' := abRes S.X₂ (show R ≤ V from inf_le_left) b +
    S.f.hom.app (op R) (abRes S.X₁ inf_le_right d)
  have hb' : S.g.hom.app (op R) b' = abRes S.X₃ le_top s := by
    have hw := congrArg (fun z => z (abRes S.X₁ (show R ≤ D from inf_le_right) d))
      (congrArg (fun z => z.hom.app (op R)) S.zero)
    change S.g.hom.app _ (S.f.hom.app _ _) = 0 at hw
    unfold b'
    rw [map_add, hw, add_zero, app_abRes, hb, abRes_abRes]
  have ht : abRes S.X₂ (inf_le_left : U ⊓ R ≤ U) a = abRes S.X₂ inf_le_right b' := by
    have e := congrArg (abRes S.X₁ (show U ⊓ R ≤ (U ⊓ V) ⊓ D by rw [inf_assoc])) hd
    rw [abRes_abRes, abRes_abRes] at e
    have ee := congrArg (S.f.hom.app (op (U ⊓ R))) e
    rw [app_abRes, hc, map_sub, abRes_abRes, abRes_abRes] at ee
    unfold b'
    rw [map_add, abRes_abRes, ← app_abRes, abRes_abRes, ← ee]
    abel
  refine ⟨U ⊔ R, lt_of_le_not_ge le_sup_left (fun hh => hx (hh (Or.inr ⟨hxv, hxd⟩))), ?_⟩
  exact glue_lifts S.g le_sup_left le_sup_right le_rfl (abRes S.X₃ le_top s) a b'
    (by rw [ha, abRes_abRes]) (by rw [hb', abRes_abRes]) ht

/-- Pointwise extension of differences is sufficient for vanishing of H¹. -/
theorem extension_nativeH1_zero [NoetherianSpace X] [HasExt.{0} (AdditiveSheaves X)]
    (F : AdditiveSheaves X) (he : ExtendsAcrossPoints F) : Subsingleton (F.H 1) := by
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
    (cokernel.condition (Injective.ι F))
  have h : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
  apply subsingleton_H1_of_global_surjective S h
  intro s
  let good : Set (Opens X) :=
    {U | ∃ t : S.X₂.obj.obj (op U), S.g.hom.app (op U) t = abRes S.X₃ le_top s}
  have hne : good.Nonempty := by
    refine ⟨⊥, 0, ?_⟩
    apply TopCat.Presheaf.IsSheaf.section_ext S.X₃.property
    intro _ hx
    exact hx.elim
  obtain ⟨U, ⟨t, ht⟩, hmax⟩ := wellFounded_gt.has_min good hne
  have hU : U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    by_contra hx
    obtain ⟨W, hw, hl⟩ := enlarge_lift S h he s U t ht hx
    exact hmax W hl hw
  subst U
  refine ⟨t, ht.trans ?_⟩
  change S.X₃.obj.map (homOfLE le_top).op s = s
  rw [show (homOfLE (le_top : (⊤ : Opens X) ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _,
    S.X₃.obj.map_id]
  rfl

end WP.NefFoundations.NativeCuts
