import Papers.WP.Proof.AlgebraicGeometry.NativeStructureSheafOpenRestriction

/-! Two actual affine lifts, an actual structure-sheaf difference, and native derived H1. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.AlgebraicGeometry.ProjectiveH1
open AffineH1

/-- Local lifts on two genuine opens determine a global lift when every kernel
section on their overlap is a difference of local sections. -/
theorem global_surjective_of_two_open_charts
    {X : Scheme.{u}} {F I Q : AdditiveSheaves X} (U : Bool → X.Opens)
    (hcover : iSup U = ⊤)
    (hsplit : ∀ c : F.obj.obj (op (U false ⊓ U true)),
      ∃ a₀ : F.obj.obj (op (U false)), ∃ a₁ : F.obj.obj (op (U true)),
        abRes F inf_le_right a₁ - abRes F inf_le_left a₀ = c)
    (i : F ⟶ I) (p : I ⟶ Q) (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact)
    (localLift : ∀ b, Function.Surjective (p.hom.app (op (U b)))) :
    Function.Surjective (p.hom.app (op ⊤)) := by
  classical
  let S := ShortComplex.mk i p w
  have : Mono i := hS.mono_f
  intro q
  obtain ⟨s₀, hs₀⟩ := localLift false (abRes Q le_top q)
  obtain ⟨s₁, hs₁⟩ := localLift true (abRes Q le_top q)
  have hz : p.hom.app (op (U false ⊓ U true))
      (abRes I inf_le_right s₁ - abRes I inf_le_left s₀) = 0 := by
    rw [map_sub, app_abRes, app_abRes, hs₁, hs₀, abRes_abRes, abRes_abRes, sub_self]
  obtain ⟨c, hc⟩ := exists_kernel_section S hS (U false ⊓ U true) _ hz
  obtain ⟨a₀, a₁, ha⟩ := hsplit c
  let v₀ := s₀ - i.hom.app (op (U false)) a₀
  let v₁ := s₁ - i.hom.app (op (U true)) a₁
  have hpair : abRes I inf_le_left v₀ = abRes I inf_le_right v₁ := by
    have hi := congrArg (i.hom.app (op (U false ⊓ U true))) ha
    rw [map_sub, app_abRes, app_abRes, hc] at hi
    dsimp only [v₀, v₁]
    rw [map_sub, map_sub]
    apply sub_eq_zero.mp
    calc
      _ = (abRes I inf_le_right (i.hom.app (op (U true)) a₁) -
          abRes I inf_le_left (i.hom.app (op (U false)) a₀)) -
          (abRes I inf_le_right s₁ - abRes I inf_le_left s₀) := by abel
      _ = 0 := sub_eq_zero.mpr hi
  have hpair' {W : X.Opens} (h₀ : W ≤ U false) (h₁ : W ≤ U true) :
      abRes I h₀ v₀ = abRes I h₁ v₁ := by
    have hh := congrArg (abRes I (le_inf h₀ h₁)) hpair
    simpa only [abRes_abRes] using hh
  let v : ∀ b, I.obj.obj (op (U b)) | false => v₀ | true => v₁
  have vfalse : v false = v₀ := rfl
  have vtrue : v true = v₁ := rfl
  have hcompat : TopCat.Presheaf.IsCompatible I.obj U v := by
    intro a b
    cases a <;> cases b
    · exact congrArg (fun h => I.obj.map h (v false)) (Subsingleton.elim _ _)
    · change abRes I inf_le_left (v false) = abRes I inf_le_right (v true)
      rw [vfalse, vtrue]
      exact hpair' inf_le_left inf_le_right
    · change abRes I inf_le_left (v true) = abRes I inf_le_right (v false)
      rw [vfalse, vtrue]
      exact (hpair' inf_le_right inf_le_left).symm
    · exact congrArg (fun h => I.obj.map h (v true)) (Subsingleton.elim _ _)
  obtain ⟨t, ht, _⟩ := TopCat.Sheaf.existsUnique_gluing' I U ⊤
    (fun _ => homOfLE le_top) (by rw [hcover]) v hcompat
  change ∀ b, abRes I le_top t = v b at ht
  have hv (b : Bool) : p.hom.app (op (U b)) (v b) = abRes Q le_top q := by
    have hzero (b : Bool) (a : F.obj.obj (op (U b))) :
        p.hom.app (op (U b)) (i.hom.app (op (U b)) a) = 0 :=
      congrArg (fun z => z.hom.app (op (U b)) a) w
    cases b
    · rw [vfalse]
      change p.hom.app _ (s₀ - _) = _
      rw [map_sub, hs₀, hzero, sub_zero]
    · rw [vtrue]
      change p.hom.app _ (s₁ - _) = _
      rw [map_sub, hs₁, hzero, sub_zero]
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext Q.property
  intro x _
  have hx : x ∈ iSup U := by rw [hcover]; trivial
  obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hx
  refine ⟨U b, le_top, hb, ?_⟩
  change abRes Q le_top (p.hom.app (op ⊤) t) = abRes Q le_top q
  rw [← app_abRes, ht b, hv b]

/-- Correct actual affine lifts and glue in the middle SHEAF, not a pointwise quotient. -/
theorem global_surjective_of_two_affine_charts
    {X : Scheme.{u}} (R : Bool → CommRingCat.{u}) (f : ∀ b, Spec (R b) ⟶ X)
    [∀ b, IsOpenImmersion (f b)]
    (hcover : (f false).opensRange ⊔ (f true).opensRange = ⊤)
    (hsplit : ∀ c : (structureAb X).obj.obj
        (op ((f false).opensRange ⊓ (f true).opensRange)),
      ∃ a₀ : (structureAb X).obj.obj (op (f false).opensRange),
      ∃ a₁ : (structureAb X).obj.obj (op (f true).opensRange),
        abRes (structureAb X) inf_le_right a₁ -
          abRes (structureAb X) inf_le_left a₀ = c)
    {I Q : AdditiveSheaves X} (i : structureAb X ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op ⊤)) := by
  apply global_surjective_of_two_open_charts (fun b => (f b).opensRange)
      (by simpa only [iSup_bool_eq, sup_comm] using hcover) hsplit i p w hS
  intro b
  rw [← Scheme.Hom.image_top_eq_opensRange (f b)]
  exact affineChart_surjective (f b) i p w hS

/-- The actual Ext-defined H1, using the canonical injective presentation. -/
theorem subsingleton_structure_H1_of_two_affine_charts
    {X : Scheme.{u}} (R : Bool → CommRingCat.{u}) (f : ∀ b, Spec (R b) ⟶ X)
    [∀ b, IsOpenImmersion (f b)]
    (hcover : (f false).opensRange ⊔ (f true).opensRange = ⊤)
    (hsplit : ∀ c : (structureAb X).obj.obj
        (op ((f false).opensRange ⊓ (f true).opensRange)),
      ∃ a₀ : (structureAb X).obj.obj (op (f false).opensRange),
      ∃ a₁ : (structureAb X).obj.obj (op (f true).opensRange),
        abRes (structureAb X) inf_le_right a₁ -
          abRes (structureAb X) inf_le_left a₀ = c) :
    letI := structureHasExt X
    Subsingleton ((structureAb X).H 1) := by
  let := structureHasExt X
  let F := structureAb X
  let i : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel i }
  exact subsingleton_H1_of_global_surjective S hS
    (global_surjective_of_two_affine_charts R f hcover hsplit i
      (cokernel.π i) (cokernel.condition i) hS)

end WP.AlgebraicGeometry.ProjectiveH1
