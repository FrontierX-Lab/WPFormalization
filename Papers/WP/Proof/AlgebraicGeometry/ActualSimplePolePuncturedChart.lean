import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleRingPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalSimplePoleIdealDual

/-! Functions on the actual punctured pole neighbourhood have the
coefficient and pole presentation, including over nonreduced bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

namespace ActualMarkSimplePole

variable {S X Y : Scheme.{0}} {σ : S ⟶ X} [IsClosedImmersion σ]

private abbrev res {U V : X.Opens} (h : V ≤ U) := openCoefficientRestriction (X := X) h

private theorem res_res {U V W : X.Opens} (k : W ≤ V) (h : V ≤ U)
    (z : Γ(X, U)) : res k (res h z) = res (k.trans h) z := by
  unfold res
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

private theorem glue {U V W : X.Opens} (hU : U ≤ W) (hV : V ≤ W) (hc : W ≤ U ⊔ V)
    (z : Γ(X, U)) (w : Γ(X, V))
    (he : res (inf_le_left : U ⊓ V ≤ U) z = res (inf_le_right : U ⊓ V ≤ V) w) :
    ∃ y : Γ(X, W), res hU y = z ∧ res hV y = w := by
  let O : Bool → X.Opens | false => U | true => V
  let b : ∀ i, Γ(X, O i) | false => z | true => w
  have hO : W ≤ iSup O := by simpa only [iSup_bool_eq, O, sup_comm] using hc
  have h : ∀ i, O i ≤ W | false => hU | true => hV
  have hb : TopCat.Presheaf.IsCompatible X.presheaf O b := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact he
    · let k : V ⊓ U ≤ U ⊓ V := (inf_comm V U).le
      have ha := congrArg (res k) he
      rw [res_res, res_res] at ha
      exact ha.symm
    · rfl
  obtain ⟨y,hy,_⟩ := X.sheaf.existsUnique_gluing' O W (fun i => homOfLE (h i)) hO b hb
  exact ⟨y,hy false,hy true⟩

variable (c : X ⟶ Y) (B : Y.affineOpens)
    (s : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val))

private abbrev W := c ⁻¹ᵁ B.val
private abbrev V := W c B ⊓ actualSectionComplement σ
private abbrev A := Γ(Y, B.val)
private abbrev I := (σ ≫ c).ker.ideal B

include s in
private theorem cover : W c B ≤ s.U.val ⊔ V (σ := σ) c B := by
  intro x hx
  by_cases h : x ∈ Set.range σ
  · exact Or.inl (s.covers h)
  · exact Or.inr ⟨hx,h⟩

private abbrev E := s.U.val ⊓ actualSectionComplement σ
private abbrev r := res (X := X) (show E c B s ≤ s.U.val from inf_le_left)
private abbrev w := res (X := X) (show E c B s ≤ V (σ := σ) c B from
  inf_le_inf_right _ s.inside)

private theorem agrees (x : A B) :
    r c B s (onChart c B s x) = w c B s (offMark (σ := σ) c B x) := by
  unfold r w onChart offMark
  rw [RingHom.comp_apply, RingHom.comp_apply, res_res, res_res]

private theorem loc : letI := (r c B s).toAlgebra
    IsLocalization.Away s.t Γ(X, E c B s) := by
  let _ := (r c B s).toAlgebra
  exact s.U.property.isLocalization_of_eq_basicOpen s.t (homOfLE inf_le_left) s.basic.symm

private theorem injective : Function.Injective (r c B s) := by
  let _ := (r c B s).toAlgebra
  let _ : IsLocalization.Away s.t Γ(X, E c B s) := loc c B s
  apply IsLocalization.injective (M := Submonoid.powers s.t) Γ(X, E c B s)
  rintro _ ⟨n,rfl⟩
  exact pow_mem (mem_nonZeroDivisors_iff_right.mpr fun _ he =>
    s.regular.right (he.trans (zero_mul _).symm)) n

private theorem sigma_bijective : Function.Bijective
    (openCoefficientRestriction (σ.preimage_mono s.inside)) := by
  have he : σ ⁻¹ᵁ s.U.val = σ ⁻¹ᵁ W c B := le_antisymm (σ.preimage_mono s.inside)
    (fun x _ => s.covers (Set.mem_range_self x))
  have hh : (homOfLE (σ.preimage_mono s.inside)).op = (eqToIso he).op.hom :=
    Subsingleton.elim _ _
  unfold openCoefficientRestriction
  rw [hh]
  exact ConcreteCategory.bijective_of_isIso (S.presheaf.mapIso (eqToIso he).op).hom

private theorem sigma_res (x : A B) :
    σ.app s.U.val (onChart c B s x) =
      openCoefficientRestriction (σ.preimage_mono s.inside) ((σ ≫ c).app B.val x) := by
  rw [Scheme.Hom.comp_app]
  exact ConcreteCategory.congr_hom (σ.naturality (homOfLE s.inside).op) (c.app B.val x)

private theorem chart_iff [IsClosedImmersion (σ ≫ c)] (x : A B) :
    s.t ∣ onChart c B s x ↔ x ∈ I (σ := σ) c B := by
  rw [← Ideal.mem_span_singleton, ← s.generator, σ.ker_apply, RingHom.mem_ker, I,
    (σ ≫ c).ker_apply, RingHom.mem_ker]
  change σ.app s.U.val (onChart c B s x) = 0 ↔ (σ ≫ c).app B.val x = 0
  rw [sigma_res, ← map_zero (openCoefficientRestriction (σ.preimage_mono s.inside)),
    (sigma_bijective c B s).1.eq_iff]

variable [IsClosedImmersion (σ ≫ c)] [IsIso (c.app B.val)]

private def ringPole :
    ActualSimplePoleRing.Pole (offMark (σ := σ) c B) s.f s.t (r c B s) (w c B s) where
  chart := onChart c B s
  a := s.a
  agrees := agrees c B s
  pole := s.pole
  inj := injective c B s
  unit := by
    let _ := (r c B s).toAlgebra
    let _ : IsLocalization.Away s.t Γ(X, E c B s) := loc c B s
    exact IsLocalization.Away.algebraMap_isUnit s.t
  constant := by
    intro x y hxy
    apply ((ConcreteCategory.isIso_iff_bijective (c.app B.val)).mp inferInstance).1
    apply X.sheaf.eq_of_locally_eq₂ (homOfLE s.inside)
      (homOfLE (show V (σ := σ) c B ≤ W c B from inf_le_left)) (cover c B s)
    · apply injective c B s
      exact (agrees c B s x).trans ((congrArg (w c B s) hxy).trans (agrees c B s y).symm)
    · exact hxy
  lift := by
    intro z
    obtain ⟨b,hb⟩ := (sigma_bijective c B s).2 (σ.app s.U.val z)
    obtain ⟨x,hx⟩ := (σ ≫ c).app_surjective _ B.property b
    refine ⟨x,?_⟩
    rw [← Ideal.mem_span_singleton, ← s.generator, σ.ker_apply, RingHom.mem_ker]
    change σ.app s.U.val (z - onChart c B s x) = 0
    rw [map_sub,sigma_res,hx,hb,sub_self]
  glue := by
    intro z y he
    let m : V (σ := σ) c B ≤ W c B := inf_le_left
    let D := s.U.val ⊓ V (σ := σ) c B
    let k : D ≤ E c B s := le_inf inf_le_left (inf_le_right.trans inf_le_right)
    have h := congrArg (res k) he
    unfold r w at h
    rw [res_res, res_res] at h
    obtain ⟨b,_,hb⟩ := glue s.inside m (cover c B s) z y h
    obtain ⟨x,hx⟩ := (ConcreteCategory.bijective_of_isIso (c.app B.val)).2 b
    exact ⟨x,(congrArg (res m) hx).trans hb⟩
  finite := by
    intro y
    let _ := (r c B s).toAlgebra
    let _ : IsLocalization.Away s.t Γ(X, E c B s) := loc c B s
    obtain ⟨n,z,hz⟩ := IsLocalization.Away.surj s.t (w c B s y)
    exact ⟨n,z,hz.symm.trans (mul_comm _ _)⟩

/-- Any chart generated by the coefficients and one pole is the punctured
chart once the obvious retained-ideal relations and evaluations hold. -/
theorem punctured_bijective {C : Type} [CommRing C] (p : A B →+* C) (u : C)
    (q : C →+* Γ(X, V (σ := σ) c B))
    (hi : ∀ a, q (p a) = offMark (σ := σ) c B a) (hf : q u = s.f)
    (hgen : ∀ R : Subring C, (∀ a, p a ∈ R) → u ∈ R → R = ⊤)
    (hrel : ∀ x : I (σ := σ) c B, ∃ b, p x.val * u = p b) :
    Function.Bijective q := by
  refine ⟨(ringPole c B s).injective p u q hi hf hgen ?_,
    (ringPole c B s).surjective p u q hi hf⟩
  intro a ha
  exact hrel ⟨a,(chart_iff c B s a).mp ha⟩

end ActualMarkSimplePole

end WP.AlgebraicGeometry.MarkedCurves
