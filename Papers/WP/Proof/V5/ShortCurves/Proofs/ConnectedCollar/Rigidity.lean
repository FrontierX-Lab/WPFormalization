import Papers.WP.Proof.V5.ShortCurves.Proofs.ConnectedCollar.Lift
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.BoundedGeodesic

noncomputable section
universe u v g
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCollar
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set Metric
open WP.V5.Stage1.CollarLifted WP.V5.Stage1.NativeSeparation
open WP.Geometry.HyperbolicModel.Axial Classification

lemma primitive_axis_deck_ne_one (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S)
    (β : C.Primitive) : (C.representative β).deck ≠ 1 := by
  intro he
  have ht := (C.representative β).translates 0
  rw [he] at ht
  have hp := (C.representative β).isometry.injective ht
  change 0=0+(C.representative β).period at hp
  linarith [(C.representative β).period_pos]

lemma primitive_power_generator_or_inverse {G : Type g} [Group G] (a c : G)
    (ha : a ≠ 1) (hprim : ∀ η : G, ∀ m : ℕ, 2 ≤ m → η^m ≠ a)
    (n : ℤ) (hn : a=c^n) : a=c ∨ a=c⁻¹ := by
  subst a
  rcases n with n | n
  · cases n with
    | zero => exact False.elim (ha (by simp))
    | succ n =>
      cases n with
      | zero => exact Or.inl (by simp)
      | succ n => exact False.elim (hprim c (n+2) (by omega)
          (by rw [Int.ofNat_eq_natCast,zpow_natCast]))
  · cases n with
    | zero => exact Or.inr (by simp)
    | succ n => exact False.elim (hprim c⁻¹ (n+2) (by omega)
        (by simp [zpow_negSucc,inv_pow]))

/-- A complete primitive source axis carried by the original simple axis
represents that same unoriented primitive class. This is proved using actual
source simplicity and ambient primitivity, with no centralizer input. -/
theorem primitive_class_eq_of_axis_subset (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (hsimple : SimpleTrace B α) (δ : B.surface.Γ)
    (hsub : range (fun t => δ.val ((B.curves.representative β).axis t)) ⊆
      range (B.curves.representative α).axis) : α=β := by
  obtain ⟨s,hs⟩ := hsub (mem_range_self 0)
  obtain ⟨t,ht⟩ := hsub (mem_range_self (B.curves.representative β).period)
  have hmove : (δ*(B.curves.representative β).deck*δ⁻¹).val
      ((B.curves.representative α).axis s)=(B.curves.representative α).axis t := by
    rw [hs,ht]
    change δ.val ((B.curves.representative β).deck.val
      (δ.val.symm (δ.val ((B.curves.representative β).axis 0)))) = _
    rw [IsometryEquiv.symm_apply_apply,(B.curves.representative β).translates,zero_add]
  obtain ⟨n,hn⟩ := actual_simple_axis_intersection_deck_power B α hsimple _ t s hmove
  let c := δ⁻¹*(B.curves.representative α).deck*δ
  have hpow : (B.curves.representative β).deck=c^n := by
    dsimp [c]
    have hcform : δ⁻¹*(B.curves.representative α).deck*δ =
        δ⁻¹*(B.curves.representative α).deck*(δ⁻¹)⁻¹ := by rw [inv_inv]
    rw [hcform,conj_zpow,←hn]
    group
  obtain hsame | hinv := primitive_power_generator_or_inverse _ c
    (primitive_axis_deck_ne_one B.surface B.curves β)
    (B.curves.representative β).primitive n hpow
  have hclass : B.curves.classOf (B.curves.representative α)=
      B.curves.classOf (B.curves.representative β) := by
    apply (B.curves.class_eq_iff _ _).mpr
    refine ⟨δ⁻¹,Or.inl ?_⟩
    simpa only [inv_inv] using hsame
  simpa only [B.curves.class_representative] using hclass
  have hclass : B.curves.classOf (B.curves.representative α)=
      B.curves.classOf (B.curves.representative β) := by
    apply (B.curves.class_eq_iff _ _).mpr
    refine ⟨δ⁻¹,Or.inr ?_⟩
    dsimp [c] at hinv
    simpa only [mul_inv_rev,inv_inv,mul_assoc] using hinv
  simpa only [B.curves.class_representative] using hclass

/-- Actual physical source axes have genuine standard H² frames. -/
lemma source_axis_frames (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (δ : B.surface.Γ) :
    ∃ P Q : SL(2, ℝ),
      range (B.curves.representative α).axis=range (conjugateAxis P) ∧
      range (fun t => δ.val ((B.curves.representative β).axis t))=range (conjugateAxis Q) := by
  obtain ⟨M,hM⟩ := B.surface.orientation_preserving (B.curves.representative α).deck
  obtain ⟨N,hN⟩ := B.surface.orientation_preserving (B.curves.representative β).deck
  obtain ⟨D,hD⟩ := B.surface.orientation_preserving δ
  let hHM := WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_hyperbolic B.surface B.curves α M hM
  let hHN := WP.V5.Stage1.CollarExcursions.actual_primitive_matrix_hyperbolic B.surface B.curves β N hN
  let P := conjugator M hHM
  let Q := D*conjugator N hHN
  have hrα : range (B.curves.representative α).axis=range (conjugateAxis P) :=
    source_axis_range_eq_hyperbolic B.surface B.curves α M hM
  have hrβ : range (fun t => δ.val ((B.curves.representative β).axis t))=
      range (conjugateAxis Q) := by
    calc
      _ = δ.val '' range (B.curves.representative β).axis := by rw [←range_comp]; rfl
      _ = δ.val '' range (hyperbolicAxis N hHN) := by
        rw [source_axis_range_eq_hyperbolic B.surface B.curves β N hN]
      _ = range (conjugateAxis Q) := by
        rw [←range_comp]
        congr 1
        funext t
        dsimp [Q,conjugateAxis,hyperbolicAxis]
        rw [hD,mul_smul]
  exact ⟨P,Q,hrα,hrβ⟩

/-- Bounded distance between the actual complete positive-period axes
forces equality of their actual upstairs lines. -/
theorem source_axes_eq_of_bounded_tube (B : BorderedGeometry.{u,v})
    (α β : B.curves.Primitive) (δ : B.surface.Γ) (w : ℝ)
    (hbound : ∀ t : ℝ, infDist (δ.val ((B.curves.representative β).axis t))
      (range (B.curves.representative α).axis) ≤ w) :
    range (fun t => δ.val ((B.curves.representative β).axis t)) =
      range (B.curves.representative α).axis := by
  obtain ⟨P,Q,hrα,hrβ⟩ := source_axis_frames B α β δ
  have hcanonical (t : ℝ) : infDist (conjugateAxis Q t) (range (conjugateAxis P)) ≤ w := by
    obtain ⟨s,hs⟩ := (show conjugateAxis Q t ∈
      range (fun t => δ.val ((B.curves.representative β).axis t)) from
        hrβ.symm ▸ mem_range_self t)
    rw [←hrα,←hs]
    exact hbound s
  rw [hrβ,hrα]
  exact line_eq_of_bounded_tube P Q w hcanonical

/-- A distinct original complete primitive curve must leave the actual
standard collar of a simple primitive. No exit hypothesis is added. -/
theorem actual_standard_collar_exit (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (α β : B.curves.Primitive)
    (hsimple : SimpleTrace B α) (hne : α ≠ β) :
    ∃ t : ℝ, t ∉ WP.V5.Stage1.CollarExcursions.tubeParameters B α β
      (Real.arsinh (1/Real.sinh (B.curves.length α/2))) := by
  by_contra hnone
  push Not at hnone
  obtain ⟨δ,hδ⟩ := (source_tube_mem_iff B hc α _ ((B.curves.representative β).axis 0)).mp (hnone 0)
  have hstay : ∀ t : ℝ, infDist (δ.val ((B.curves.representative β).axis t))
      (range (B.curves.representative α).axis) <
      Real.arsinh (1/Real.sinh (B.curves.length α/2)) := by
    have h := source_connected_path_stays_in_tube B hc α hsimple
      (fun t => δ.val ((B.curves.representative β).axis t))
      (δ.val.continuous.comp (B.curves.representative β).isometry.continuous)
      univ isPreconnected_univ (fun t _ => by
        rw [source_project_deck_eq B.surface hc δ]
        exact hnone t) 0 (mem_univ _) hδ
    exact fun t => h t (mem_univ _)
  exact hne (primitive_class_eq_of_axis_subset B α β hsimple δ
    (source_axes_eq_of_bounded_tube B α β δ _ (fun t => (hstay t).le)).subset)

end WP.V5.Stage1.ConnectedCollar
