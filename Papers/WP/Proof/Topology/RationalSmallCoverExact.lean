import Papers.WP.Proof.Topology.RationalSmallSingularChains
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

namespace WP.Topology.RationalSingularChains
variable {S : SSet.{0}} (A B : S.Subcomplex)

def signedDiag : chains (A ⊓ B : S.Subcomplex) ⟶ chains A ⊞ chains B :=
  biprod.lift (subMap inf_le_left) (-subMap inf_le_right)

def coverSum : chains A ⊞ chains B ⟶ chains (A ⊔ B : S.Subcomplex) :=
  biprod.desc (subMap le_sup_left) (subMap le_sup_right)

@[reassoc (attr := simp)] lemma signedDiag_fst :
    signedDiag A B ≫ biprod.fst = subMap inf_le_left := by simp [signedDiag]

@[reassoc (attr := simp)] lemma signedDiag_snd :
    signedDiag A B ≫ biprod.snd = -subMap inf_le_right := by simp [signedDiag]

@[reassoc (attr := simp)] lemma inl_coverSum :
    biprod.inl ≫ coverSum A B = subMap le_sup_left := by simp [coverSum]

@[reassoc (attr := simp)] lemma inr_coverSum :
    biprod.inr ≫ coverSum A B = subMap le_sup_right := by simp [coverSum]

lemma signedDiag_coverSum : signedDiag A B ≫ coverSum A B = 0 := by
  simp [signedDiag, coverSum, biprod.lift_desc]

instance signedDiag_mono : Mono (signedDiag A B) :=
  mono_of_mono_fac (signedDiag_fst A B)

def coverSequence : ShortComplex (ChainComplex (ModuleCat ℚ) ℕ) :=
  ShortComplex.mk (signedDiag A B) (coverSum A B) (signedDiag_coverSum A B)

/-- Every generator of the supremum comes from one of the two actual summands. -/
instance coverSum_degree_epi (n : ℕ) : Epi ((coverSum A B).f n) where
  left_cancellation := by
    intro Z f g h
    apply (A ⊔ B : S.Subcomplex).toSSet.chainComplex_hom_ext
    intro σ
    rcases σ.property with hA | hB
    · have hh := congrArg (fun k =>
        ((biprod.inl : chains A ⟶ chains A ⊞ chains B).f n) ≫ k) h
      simp only [← Category.assoc, ← HomologicalComplex.comp_f, inl_coverSum] at hh
      have hx : A.toSSet.ιChainComplex (R := coefficient) ⟨σ.val, hA⟩ ≫
          (subMap (show A ≤ A ⊔ B from le_sup_left)).f n =
          (A ⊔ B : S.Subcomplex).toSSet.ιChainComplex σ :=
        SSet.ι_chainComplexMap_f A.toSSet (A ⊔ B : S.Subcomplex).toSSet
          (SSet.Subcomplex.homOfLE le_sup_left) coefficient ⟨σ.val, hA⟩
      simpa only [← Category.assoc, hx] using
        congrArg (fun k => A.toSSet.ιChainComplex (R := coefficient) ⟨σ.val, hA⟩ ≫ k) hh
    · have hh := congrArg (fun k =>
        ((biprod.inr : chains B ⟶ chains A ⊞ chains B).f n) ≫ k) h
      simp only [← Category.assoc, ← HomologicalComplex.comp_f, inr_coverSum] at hh
      have hx : B.toSSet.ιChainComplex (R := coefficient) ⟨σ.val, hB⟩ ≫
          (subMap (show B ≤ A ⊔ B from le_sup_right)).f n =
          (A ⊔ B : S.Subcomplex).toSSet.ιChainComplex σ :=
        SSet.ι_chainComplexMap_f B.toSSet (A ⊔ B : S.Subcomplex).toSSet
          (SSet.Subcomplex.homOfLE le_sup_right) coefficient ⟨σ.val, hB⟩
      simpa only [← Category.assoc, hx] using
        congrArg (fun k => B.toSSet.ιChainComplex (R := coefficient) ⟨σ.val, hB⟩ ≫ k) hh


instance inclusion_degree_mono {K : SSet.{0}} (T : K.Subcomplex) (n : ℕ) :
    Mono ((inclusion T).f n) :=
  inferInstanceAs (Mono ((SSet.chainComplexMap (SSetPair.of T.ι).hom coefficient).f n))

lemma biprod_degree_total (n : ℕ) (x : (chains A ⊞ chains B).X n) :
    (biprod.inl : chains A ⟶ chains A ⊞ chains B).f n
        ((biprod.fst : chains A ⊞ chains B ⟶ chains A).f n x) +
      (biprod.inr : chains B ⟶ chains A ⊞ chains B).f n
        ((biprod.snd : chains A ⊞ chains B ⟶ chains B).f n x) = x := by
  have h := congrArg (fun f : chains A ⊞ chains B ⟶ chains A ⊞ chains B => f.f n x)
    (biprod.total (X := chains A) (Y := chains B))
  simpa only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
    HomologicalComplex.id_f, ModuleCat.hom_add, LinearMap.add_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using h

lemma biprod_degree_ext (n : ℕ) {x y : (chains A ⊞ chains B).X n}
    (hf : (biprod.fst : chains A ⊞ chains B ⟶ chains A).f n x =
      (biprod.fst : chains A ⊞ chains B ⟶ chains A).f n y)
    (hs : (biprod.snd : chains A ⊞ chains B ⟶ chains B).f n x =
      (biprod.snd : chains A ⊞ chains B ⟶ chains B).f n y) : x = y := by
  rw [← biprod_degree_total A B n x, ← biprod_degree_total A B n y, hf, hs]

lemma coverSum_inclusion :
    coverSum A B ≫ inclusion (A ⊔ B) =
      biprod.fst ≫ inclusion A + biprod.snd ≫ inclusion B := by
  simp [coverSum, biprod.desc_eq, Preadditive.add_comp]

lemma cover_degree_exact (n : ℕ) :
    ((coverSequence A B).map
      (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) n)).Exact := by
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro x hx
  change (coverSum A B).f n x = 0 at hx
  let a := (biprod.fst : chains A ⊞ chains B ⟶ chains A).f n x
  let b := (biprod.snd : chains A ⊞ chains B ⟶ chains B).f n x
  have hh := congrArg (fun f : chains A ⊞ chains B ⟶ chains S => f.f n x)
    (coverSum_inclusion A B)
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
    ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply] at hh
  rw [hx, map_zero] at hh
  have hab : (inclusion A).f n a = (inclusion B).f n (-b) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hh.symm
  have hi : (inclusion A).f n a ∈ imageChain (A ⊓ B) n := by
    rw [imageChain_inf]
    exact ⟨⟨a, rfl⟩, ⟨-b, hab.symm⟩⟩
  obtain ⟨z, hz⟩ := hi
  have ha : (subMap (show A ⊓ B ≤ A from inf_le_left)).f n z = a := by
    apply (ModuleCat.mono_iff_injective ((inclusion A).f n)).mp inferInstance
    have h := congrArg (fun k : chains (A ⊓ B : S.Subcomplex) ⟶ chains S => k.f n z)
      (subMap_inclusion (show A ⊓ B ≤ A from inf_le_left))
    exact h.trans hz
  have hb : -(subMap (show A ⊓ B ≤ B from inf_le_right)).f n z = b := by
    apply (ModuleCat.mono_iff_injective ((inclusion B).f n)).mp inferInstance
    have h := congrArg (fun k : chains (A ⊓ B : S.Subcomplex) ⟶ chains S => k.f n z)
      (subMap_inclusion (show A ⊓ B ≤ B from inf_le_right))
    calc
      _ = -(inclusion B).f n
          ((subMap (show A ⊓ B ≤ B from inf_le_right)).f n z) := map_neg _ _
      _ = -(inclusion A).f n a := congrArg Neg.neg (h.trans hz)
      _ = (inclusion B).f n b := by rw [hab, map_neg, neg_neg]
  refine ⟨z, ?_⟩
  apply biprod_degree_ext A B n
  · have h := congrArg (fun k : chains (A ⊓ B : S.Subcomplex) ⟶ chains A => k.f n z)
      (signedDiag_fst A B)
    exact h.trans ha
  · change (biprod.snd : chains A ⊞ chains B ⟶ chains B).f n
      ((signedDiag A B).f n z) = b
    have h := congrArg (fun k : chains (A ⊓ B : S.Subcomplex) ⟶ chains B => k.f n z)
      (signedDiag_snd A B)
    simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply,
      HomologicalComplex.neg_f_apply, ModuleCat.hom_neg,
      LinearMap.neg_apply] using h.trans hb

lemma cover_shortExact : (coverSequence A B).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact { exact := cover_degree_exact A B n
          mono_f := by
            apply (ModuleCat.mono_iff_injective _).mpr
            intro x y hxy
            apply (ModuleCat.mono_iff_injective
              ((inclusion (A ⊓ B : S.Subcomplex)).f n)).mp inferInstance
            have h := congrArg (fun z => (biprod.fst : chains A ⊞ chains B ⟶ chains A).f n z) hxy
            have hh := congrArg
              (fun k : chains (A ⊓ B : S.Subcomplex) ⟶ chains A => k.f n)
              (signedDiag_fst A B)
            have hx := congrArg (fun k => k x) hh
            have hy := congrArg (fun k => k y) hh
            have eqA := hx.symm.trans (h.trans hy)
            have hh' := congrArg
              (fun k : chains (A ⊓ B : S.Subcomplex) ⟶ chains S => k.f n)
              (subMap_inclusion (show A ⊓ B ≤ A from inf_le_left))
            exact (congrArg (fun k => k x) hh').symm.trans
              ((congrArg ((inclusion A).f n) eqA).trans (congrArg (fun k => k y) hh'))
          epi_g := coverSum_degree_epi A B n }

end WP.Topology.RationalSingularChains
